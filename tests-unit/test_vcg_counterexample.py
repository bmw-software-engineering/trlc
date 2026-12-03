import os
import shutil
import tempfile
import types
import unittest

from trlc.errors import Message_Handler, TRLC_Error
from trlc.trlc import Source_Manager
from trlc import ast
from trlc.vcg import VCG


class List_Handler(Message_Handler):
    def __init__(self):
        super().__init__()
        self.messages = []

    def emit(self, location, kind, message, fatal=True, extrainfo=None, category=None):
        self.messages.append((kind, message))
        if fatal:
            raise TRLC_Error(location, kind, message)


class Test_VCG_Counterexample(unittest.TestCase):
    """Counter-examples must not list frozen components."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp()

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_frozen_component_not_in_counterexample(self):
        path = os.path.join(self.tmp, "foo.rsl")
        with open(path, "w", encoding="utf-8") as f:
            f.write(
                "package Foo\n"
                "type T {\n"
                "  a optional Integer\n"
                "  b optional Integer\n"
                "}\n"
                "type Q extends T {\n"
                "  freeze a = 42\n"
                "}\n"
            )
        mh = List_Handler()
        sm = Source_Manager(mh=mh, lint_mode=True, error_recovery=False)
        sm.register_rsl_file(path)
        stab = sm.process()
        n_pkg = stab.lookup_assuming(mh, "Foo", ast.Package)
        n_ctyp = n_pkg.symbols.lookup_assuming(mh, "Q", ast.Record_Type)
        comp_a = [c for c in n_ctyp.all_components() if c.name == "a"][0]
        self.assertTrue(n_ctyp.is_frozen(comp_a))

        # Only the name helpers and value formatting of VCG are used,
        # so we call create_counterexample on a stand-in object. This
        # avoids needing the optional solver to produce a model.
        stub = types.SimpleNamespace(
            n_ctyp=n_ctyp,
            tr_component_value_name=lambda c: c.name + ".value",
            tr_component_valid_name=lambda c: c.name + ".valid",
            value_to_trlc=lambda n_typ, value: str(value),
        )
        values = {
            "a.value": 42,
            "a.valid": True,
            "b.value": 7,
            "b.valid": True,
        }
        text = VCG.create_counterexample(stub, "sat", values)

        self.assertNotIn("a = 42", text)
        self.assertIn("b = 7", text)
