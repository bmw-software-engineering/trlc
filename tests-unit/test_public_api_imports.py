import unittest

# Import "trlc.ast", but distinguish it from Python's standard-library ast module.
from trlc import ast as trlc_ast


PUBLIC_AST_CLASSES = (
    "Action",
    "Array_Aggregate",
    "Array_Type",
    "Binary_Expression",
    "Boolean_Literal",
    "Builtin_Boolean",
    "Builtin_Decimal",
    "Builtin_Function",
    "Builtin_Integer",
    "Builtin_Numeric_Type",
    "Builtin_String",
    "Builtin_Type",
    "Check",
    "Check_Block",
    "Compilation_Unit",
    "Composite_Component",
    "Composite_Type",
    "Concrete_Type",
    "Conditional_Expression",
    "Decimal_Literal",
    "Entity",
    "Enumeration_Literal",
    "Enumeration_Literal_Spec",
    "Enumeration_Type",
    "Expression",
    "Field_Access_Expression",
    "Implicit_Null",
    "Integer_Literal",
    "Literal",
    "Name_Reference",
    "Node",
    "Null_Literal",
    "Package",
    "Quantified_Expression",
    "Quantified_Variable",
    "Range_Test",
    "Record_Object",
    "Record_Reference",
    "Record_Type",
    "Section",
    "Separator",
    "String_Literal",
    "Symbol_Table",
    "Tuple_Aggregate",
    "Tuple_Type",
    "Type",
    "Typed_Entity",
    "Unary_Expression",
    "Value",
)


class TestPublicApiImports(unittest.TestCase):
    def test_documented_ast_classes_are_importable(self):
        for name in PUBLIC_AST_CLASSES:
            with self.subTest(name=name):
                self.assertIsInstance(getattr(trlc_ast, name), type)


if __name__ == "__main__":
    unittest.main()
