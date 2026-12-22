#!/usr/bin/env python3
#
# TRLC - Treat Requirements Like Code
# Copyright (C) 2022-2026 Bayerische Motoren Werke Aktiengesellschaft (BMW AG)
# Copyright (C) 2024-2025 Florian Schanda
#
# This file is part of the TRLC Python Reference Implementation.
#
# TRLC is free software: you can redistribute it and/or modify it
# under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# TRLC is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
# or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General Public
# License for more details.
#
# You should have received a copy of the GNU General Public License
# along with TRLC. If not, see <https://www.gnu.org/licenses/>.

from abc import ABCMeta, abstractmethod

from trlc.errors import Location
from trlc.lexer import Token


class Node(metaclass=ABCMeta):
    """Base class for all AST items.

    :attribute location: source location
    :type: Location
    """

    def __init__(self, location):
        # lobster-exclude: Constructor only declares variables
        assert isinstance(location, Location)
        self.location = location

    def set_ast_link(self, tok):
        assert isinstance(tok, Token)
        tok.ast_link = self

    def write_indent(self, indent, message):  # pragma: no cover
        # lobster-exclude: Debugging feature
        assert isinstance(indent, int)
        assert indent >= 0
        assert isinstance(message, str)
        print(" " * (3 * indent) + message)

    @abstractmethod
    def dump(self, indent=0):  # pragma: no cover
        """Visualise the parse tree.

        This can be called for any :class:`Node` or
        :class:`Symbol_Table`, and can be very helpful for debugging
        or understanding the parse tree. The dump method will produce
        output like this::

            Symbol_Table
               Builtin_Boolean
               Builtin_Integer
               Builtin_Decimal
               Builtin_String
               Builtin_Markup_String
               Builtin_Token
               Package bar
                  Symbol_Table
                     Record_Type MyType
                        Composite_Component name
                           Optional: False
                           Type: String
                        Checks
                           Error 'description is too short'
                              Anchor: description
                              Binary Binary_Operator.COMP_GT Expression
                                 Type: Boolean
                                 Unary Unary_Operator.STRING_LENGTH Expression
                                    Type: Integer
                                    Name Reference to description
                                 Integer Literal 10
               Package instances
                  Symbol_Table
                     Record_Object SomeThing
                        Type: MyType
                        Field description: "Potato"
               Builtin_Function endswith
               Builtin_Function len
               Builtin_Function matches
               Builtin_Function startswith
               Builtin_Function oneof

        """
        assert isinstance(indent, int) and indent >= 0
        assert False, f"dump not implemented for {self.__class__.__name__}"
        # lobster-exclude: Debugging feature


Node.__module__ = "trlc.ast"
