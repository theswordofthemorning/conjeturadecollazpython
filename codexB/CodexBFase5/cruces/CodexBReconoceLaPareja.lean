import CodexBLeeElCentro

/- Codex B · Si las pendientes y el orden discrepan, las dos
   listas de pesos hasta la mayor de las fechas identifican los dos
   enteros. Se puede prescindir del padre y del valor de la V. -/
namespace CodexBReconoceLaPareja
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBBitsDeLaRed (entero)
open CodexBTrasladaCita (inicial)
attribute [local irreducible] Salidas.T iterar peso
variable {a A b B i j d D n : ℕ}
set_option maxHeartbeats 2000000

theorem variacion (p : a ≡ A [MOD 2^i]) (e : A=a+d) :
    2^i*iterar i A=2^i*iterar i a+3^peso i a*d := by
  obtain ⟨t,l⟩ := (Nat.modEq_iff_dvd' (by omega : a≤A)).mp p
  rw [e,show d=2^i*t by omega,(alzar _ _ _).1];ring

theorem distinta (g : iterar i a = iterar j b) (h : iterar i A = iterar j B)
    (p : a ≡ A [MOD 2^i]) (q : b ≡ B [MOD 2^j])
    (e : A=a+d) (f : B=b+d) (u : 2^j*3^peso i a≠2^i*3^peso j b) : d=0 := by
  have c := congrArg (fun t=>2^j*t) (variacion p e)
  have r := congrArg (fun t=>2^i*t) (variacion q f)
  rw [g,h,mul_left_comm,mul_add,mul_left_comm (2^j) (2^i),
      ←mul_assoc (2^j) (3^_)] at c
  rw [mul_add,←mul_assoc (2^i) (3^_)] at r
  exact (mul_eq_mul_right_iff.mp (Nat.add_left_cancel (c.symm.trans r))).resolve_left u

theorem resta (f : a≤b) (g : A≤B) (p : a ≡ A [MOD n]) (q : b ≡ B [MOD n])
    (l : b<a+n) (r : B<A+n) : b-a=B-A := by
  have t : b-a ≡ B-A [MOD n] := by
    apply Nat.ModEq.add_left_cancel p
    rwa [Nat.add_sub_of_le f,Nat.add_sub_of_le g]
  unfold Nat.ModEq at t
  rwa [Nat.mod_eq_of_lt (by omega : b-a<n),Nat.mod_eq_of_lt (by omega : B-A<n)] at t

theorem igualdad (g : iterar i a = iterar j b) (h : iterar i A = iterar j B)
    (u : 2^j*3^peso i a<2^i*3^peso j b) (f : a≤b) (r : A≤B)
    (p : a ≡ A [MOD 2^D]) (q : b ≡ B [MOD 2^D])
    (l : i≤D) (w : j≤D) (c : peso i a=peso i A) (t : peso j b=peso j B) :
    a=A ∧ b=B := by
  have m : 2^j*3^peso i A<2^i*3^peso j B := by rwa [←c,←t]
  have H := Nat.pow_le_pow_right (by decide : 0<2) l
  have S := resta f r p q ((inicial g.symm u.le).trans_le (Nat.add_le_add_left H _))
    ((inicial h.symm m.le).trans_le (Nat.add_le_add_left H _))
  have P := p.of_dvd (Nat.pow_dvd_pow 2 l)
  have Q := q.of_dvd (Nat.pow_dvd_pow 2 w)
  rcases le_total a A with e|e
  · have := distinta g h P Q (show A=a+(A-a) by omega) (by omega) u.ne
    omega
  have := distinta h g P.symm Q.symm (show a=A+(a-A) by omega) (by omega) m.ne
  omega

theorem basta (g : iterar i a = iterar j b) (h : iterar i A = iterar j B)
    (u : 2^j*3^peso i a<2^i*3^peso j b) (f : a≤b) (r : A≤B)
    (l : i≤D) (w : j≤D) (p : ∀ k≤D, peso k a=peso k A)
    (q : ∀ k≤D, peso k b=peso k B) : a=A ∧ b=B :=
  igualdad g h u f r (entero p) (entero q) l w (p i l) (q j w)

end CodexBReconoceLaPareja
#print axioms CodexBReconoceLaPareja.variacion
#print axioms CodexBReconoceLaPareja.distinta
#print axioms CodexBReconoceLaPareja.resta
#print axioms CodexBReconoceLaPareja.igualdad
#print axioms CodexBReconoceLaPareja.basta
