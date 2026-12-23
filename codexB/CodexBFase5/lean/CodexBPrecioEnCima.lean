import CodexBFranjaRecord

/- Codex B · Cuando un origen es la entrada de precio de una cima
   alta, su precio allí tiene que superar un umbral explícito.
   Una sola derrota previa permite excluir todas las cimas lejanas. -/
namespace CodexBPrecioEnCima
open Salidas Reinicios CodexBRecordPrecio CodexBEsperaPrecio CodexBPrecioSexto
open CodexBImparesDistintos CodexBArbolCima CodexBPesoArbol CodexBPodaRecord
open CodexBPrecioTecho CodexBRecordCercano
variable {x z i j d n b r C P : ℕ}

theorem sobre (p : 0<x) (q : 0<C) (g : Llega b n x)
    (h : C*x≤r^5) (w : 2*(C*x)*r≤b+1) : 2^n*C<3^peso n x := by
  let A := C*x
  let R := b+1
  have l : 0<A := Nat.mul_pos q p
  have k : 32*A^6≤R^5 := calc
    _ = 32*A^5*A := by ring
    _ ≤ 32*A^5*r^5 := Nat.mul_le_mul_left _ h
    _ = (2*A*r)^5 := by ring
    _ ≤ _ := Nat.pow_le_pow_left w _
  have y : (1+12*n)*A^6<R^6 := calc
    _ < (32*R)*A^6 := Nat.mul_lt_mul_of_pos_right
      (by have := profundidad g;unfold R;omega) (by positivity)
    _ = R*(32*A^6) := by ring
    _ ≤ R*R^5 := Nat.mul_le_mul_left _ k
    _ = _ := by ring
  by_contra! a
  have d : Distintos x n := fun i u j v _=>distintos g i u.le j v
  have e := bajo p d a
  rw [g.1] at e
  exact y.not_ge (e.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Cota.tope _ _)) _)))

theorem mayor (v : Mejora x n z d) :
    2^n*C<3^peso n x → 2^d*C<3^peso d z := by
  intro u
  have g : 2^d*3^peso n x≤2^n*3^peso d z := by unfold Mejora at v;omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  rw [mul_left_comm]
  exact (Nat.mul_lt_mul_of_pos_left u (by positivity)).trans_le g

theorem hereda (u : Record x (j+r)) (t : iterar i z=iterar j x)
    (p : 0<r) (h : 2^(i+r)*3^i<3^peso (i+r) z) : Record z (i+r) := by
  refine ⟨by omega,?_⟩
  intro n a
  rcases lt_or_ge n i with w|w
  · have d := (Cota.tope n z).trans w.le
    exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) d)).trans_lt h).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [salta,t,←salta]
  exact u.2 _ (by omega)

def limite (x i j : ℕ) := 2^j*x+2*(3^i*x)*(3^i*x)

theorem acota (w : CodexBLecturaCima.Izquierda b n x) (q : 0<z)
    (e : iterar i z=iterar j x) (u : Mejora x j z i) : b+1≤limite x i j := by
  by_contra! t
  unfold limite at t
  have a := w.1.1
  have f := CodexBUmbralArbol.original a
  have r : Record x n := a.2.2.resolve_left w.1.2.1.ne'
  have g : j<n := by
    by_contra! l
    have h := (CodexBReservaCaja.cota x n).trans (Nat.mul_le_mul_right x
      (Nat.pow_le_pow_right (by decide) l))
    rw [f.1] at h
    omega
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le g.le
  subst n
  have m := CodexBOrdenPrecio.sigue e u d
  have y := sobre a.1 (by positivity : 0<3^i) f
    (Nat.le_self_pow (by decide : 5≠0) (3^i*x)) (by omega)
  have h := hereda r e (by omega : 0<d) (mayor m y)
  have b' : iterar (i+d) z=b+1 := by rw [sumar,e,←sumar,f.1]
  exact w.2 _ _ ((CodexBUmbralArbol.rama_raiz _ _ _).mpr
    ⟨⟨q,b',.inr h⟩,h.1⟩) m

end CodexBPrecioEnCima

#print axioms CodexBPrecioEnCima.sobre
#print axioms CodexBPrecioEnCima.hereda
#print axioms CodexBPrecioEnCima.acota
