import unittest

from trlc import ast as trlc_ast
from trlc.errors import Location, Message_Handler


def make_enum(name, literal_names):
    package = trlc_ast.Package(
        "DemoPkg", Location("test"), trlc_ast.Symbol_Table(), False
    )
    enum = trlc_ast.Enumeration_Type(
        name=name,
        description=None,
        location=Location("test"),
        package=package,
    )
    mh = Message_Handler()
    for literal_name in literal_names:
        literal = trlc_ast.Enumeration_Literal_Spec(
            name=literal_name,
            description=None,
            location=Location("test"),
            enum=enum,
        )
        enum.literals.register(mh, literal)
    return enum


class TestEnumerationGetExampleValue(unittest.TestCase):
    def test_single_literal(self):
        # Regression test: get_example_value() used to compute the middle
        # *index* (an int) and then access `.name` on it directly instead
        # of indexing into the options list first, raising
        # "AttributeError: 'int' object has no attribute 'name'" for any
        # enum with at least one literal.
        enum = make_enum("Mode", ["Fast"])
        self.assertEqual(enum.get_example_value(), "Mode.Fast")

    def test_multiple_literals_picks_middle_literal_name(self):
        enum = make_enum("Mode", ["Fast", "Slow"])
        self.assertEqual(enum.get_example_value(), "Mode.Slow")

    def test_no_literals_returns_error_placeholder(self):
        enum = make_enum("Empty", [])
        self.assertEqual(enum.get_example_value(), "ERROR")


if __name__ == "__main__":
    unittest.main()
