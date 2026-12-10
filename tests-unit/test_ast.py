import io
import unittest

from trlc import ast
from trlc.errors import Location, Message_Handler, TRLC_Error


class StubExpression(ast.Expression):
    def dump(self, indent=0):
        raise NotImplementedError

    def to_string(self):
        return "stub"

    def can_be_null(self):
        return False


class TestFieldAccessTypeValidation(unittest.TestCase):
    def setUp(self):
        self.location = Location("test")
        self.mh = Message_Handler(out=io.StringIO())
        package = ast.Package("Test", self.location, ast.Symbol_Table(), False)
        self.parent = ast.Record_Type(
            "Parent", None, self.location, package, None, False
        )
        child = ast.Record_Type(
            "Child", None, self.location, package, self.parent, False
        )
        self.grandchild = ast.Record_Type(
            "Grandchild", None, self.location, package, child, False
        )
        self.other = ast.Record_Type("Other", None, self.location, package, None, False)
        self.pair = ast.Tuple_Type("Pair", None, self.location, package)
        self.other_pair = ast.Tuple_Type("OtherPair", None, self.location, package)
        integer = ast.Builtin_Integer()
        self.record_field = ast.Composite_Component(
            "field", None, self.location, self.parent, integer, False
        )
        self.tuple_field = ast.Composite_Component(
            "field", None, self.location, self.pair, integer, False
        )

    def test_ensure_is_subclass_accepts_same_type_and_descendants(self):
        for typ in (self.parent, self.grandchild):
            with self.subTest(typ=typ):
                StubExpression(self.location, typ).ensure_is_subclass(
                    self.mh, self.parent
                )
        self.assertEqual(self.mh.errors, 0)

    def test_ensure_is_subclass_rejects_non_subclasses_and_null(self):
        cases = (
            (
                self.other,
                "expected expression of type Parent or a subclass, got Other instead",
            ),
            (
                self.pair,
                "expected expression of type Parent or a subclass, got Pair instead",
            ),
            (
                None,
                "expected expression of type Parent or a subclass, got null instead",
            ),
        )
        for typ, message in cases:
            with self.subTest(typ=typ):
                with self.assertRaises(TRLC_Error) as error:
                    StubExpression(self.location, typ).ensure_is_subclass(
                        self.mh, self.parent
                    )
                self.assertEqual(error.exception.message, message)

    def test_field_access_accepts_record_subclass_and_matching_tuple(self):
        """Given a record subclass or matching tuple, when accessing a field,
        then the field access expression retains that field.
        """
        for typ, field in (
            (self.grandchild, self.record_field),
            (self.pair, self.tuple_field),
        ):
            with self.subTest(typ=typ):
                access = ast.Field_Access_Expression(
                    self.mh, self.location, StubExpression(self.location, typ), field
                )
                self.assertIs(access.n_field, field)

    def test_invalid_expected_record_type_is_recoverable(self):
        prefix = StubExpression(self.location, self.parent)
        for record_type in (self.pair, None):
            with self.subTest(record_type=record_type):
                with self.assertRaises(TRLC_Error) as error:
                    prefix.ensure_is_subclass(self.mh, record_type)
                self.assertEqual(
                    error.exception.message,
                    "expected a record type for subclass validation",
                )

    def test_field_access_rejects_invalid_expected_record_type(self):
        prefix = StubExpression(self.location, self.parent)
        with self.assertRaises(TRLC_Error) as error:
            ast.Field_Access_Expression(
                self.mh, self.location, prefix, self.tuple_field
            )
        self.assertEqual(
            error.exception.message,
            "expected a record type for subclass validation",
        )

    def test_field_access_rejects_unrelated_record_and_tuple(self):
        cases = (
            (
                self.other,
                self.record_field,
                "expected expression of type Parent or a subclass, got Other instead",
            ),
            (
                self.other_pair,
                self.tuple_field,
                "expected expression of type Pair, got OtherPair instead",
            ),
        )
        for typ, field, message in cases:
            with self.subTest(typ=typ):
                with self.assertRaises(TRLC_Error) as error:
                    ast.Field_Access_Expression(
                        self.mh,
                        self.location,
                        StubExpression(self.location, typ),
                        field,
                    )
                self.assertEqual(error.exception.message, message)


if __name__ == "__main__":
    unittest.main()
