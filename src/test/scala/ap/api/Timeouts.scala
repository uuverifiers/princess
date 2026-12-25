/**
 * This file is part of Princess, a theorem prover for Presburger
 * arithmetic with uninterpreted predicates.
 * <http://www.philipp.ruemmer.org/princess.shtml>
 *
 * Copyright (C) 2026 Philipp Ruemmer <ph_r@gmx.net>
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 * 
 * * Redistributions of source code must retain the above copyright notice, this
 *   list of conditions and the following disclaimer.
 * 
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 * 
 * * Neither the name of the authors nor the names of their
 *   contributors may be used to endorse or promote products derived from
 *   this software without specific prior written permission.
 * 
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
 * DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
 * SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
 * CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
 * OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

package ap.api

import ap.parser._
import ap.basetypes.Tree

import org.scalacheck.Properties

class Timeouts extends Properties("Timeouts") {
  val filename1 = "ap/api/super_queen5-1.pri"

  def toReader(name : String) =
    new java.io.InputStreamReader(
      getClass.getClassLoader.getResourceAsStream(name))

  property("interpolation") =
    SimpleAPI.withProver { p =>
      import p._
      import IExpression._

      setConstructProofs(true)

      val (fors, List(IInterpolantSpec(Seq(left), List(right))), _) =
        extractPriInput(toReader(filename1))
      val parts = PartExtractor(fors)

      setPartitionNumber(1)

      for (INamedPart(`left`, f) <- parts)
        ?? (f)

      setPartitionNumber(2)

      for (INamedPart(`right`, f) <- parts)
        ?? (f)

      assert(??? == SimpleAPI.ProverStatus.Valid)

      // Computing interpolants takes a long time, we need to set a timeout
      try {
        withTimeout(1000) {
          getInterpolants(List(Set(1), Set(2)))
          assert(false)
        }
      } catch {
        case SimpleAPI.TimeoutException => // ok
      }

      try {
        withTimeout(1000) {
          getTreeInterpolant(Tree(Set(2), List(Tree(Set(1), List()))))
          assert(false)
        }
      } catch {
        case SimpleAPI.TimeoutException => // ok
      }

      try {
        withCounterTimeout(250) {
          getInterpolants(List(Set(1), Set(2)))
          assert(false)
        }
      } catch {
        case SimpleAPI.TimeoutException => // ok
      }

      try {
        withCounterTimeout(250) {
          getTreeInterpolant(Tree(Set(2), List(Tree(Set(1), List()))))
          assert(false)
        }
      } catch {
        case SimpleAPI.TimeoutException => // ok
      }

      true
  }
}
