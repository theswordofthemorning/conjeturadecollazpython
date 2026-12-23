import CodexBTestigoPrecio

/- Codex B · Al subir el umbral, los nombres viejos sólo se pierden.
   Sin embargo hay al menos un candidato en cada lista desde N=3. -/
namespace CodexBSiempreAlguien
open Salidas Reinicios CodexBCabezaRecord CodexBRecordFinito CodexBTestigoPrecio
open CodexBCribaPrecio
variable {k N : ℕ}

theorem alcanza (l : 0<k) (a : 2^k≤N) (h : 12*N^6<(3^k-1)^5) :
    ∃ x<2^k, Acepta N x := by
  obtain ⟨x,i,d,e,p⟩ := ganador l
  exact ⟨x,p,fuerza d (by omega) (by rwa [show iterar i x=3^k-1 by omega])⟩

theorem basta (l : 5≤k) : 12*(2^(k+1))^6<(3^k-1)^5 := by
  induction k,l using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    calc
      _ = 64*(12*(2^(i+1))^6) := by rw [pow_succ 2 (i+1)];ring
      _ < 64*(3^i-1)^5 := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 243*(3^i-1)^5 := Nat.mul_le_mul_right _ (by decide)
      _ = (3*(3^i-1))^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by rw [pow_succ 3 i];omega) _

theorem grande (a : 32≤N) : ∃ x<N, Acepta N x := by
  let k := Nat.log 2 N
  have f : 2^k≤N := Nat.pow_log_le_self 2 (by omega)
  have h : 5≤k := Nat.le_log_of_pow_le (by decide) a
  have q := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have g := (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left q.le 6)).trans_lt (basta h)
  obtain ⟨x,w,u⟩ := alcanza (by omega : 0<k) f g
  exact ⟨_,w.trans_le f,u⟩

theorem tres : Acepta 6 3 := ⟨by decide,by decide,2,by decide,by decide +kernel⟩
theorem siete : Acepta 14 7 := ⟨by decide,by decide,2,by decide,by decide +kernel⟩
theorem quince : Acepta 32 15 := ⟨by decide,by decide,2,by decide,by decide +kernel⟩

theorem siempre (a : 3≤N) : ∃ x, Acepta N x := by
  by_cases p : N≤6
  · exact ⟨_,decrece tres a p⟩
  by_cases q : N≤14
  · exact ⟨_,decrece siete (by omega) q⟩
  by_cases l : N≤32
  · exact ⟨_,decrece quince (by omega) l⟩
  obtain ⟨_,_,h⟩ := grande (by omega : 32≤N)
  exact ⟨_,h⟩

theorem no_vacia (a : 3≤N) : lista N≠[] := by
  obtain ⟨x,w⟩ := siempre a
  intro e
  have := mem.mpr w
  simp [e] at this

end CodexBSiempreAlguien

#print axioms CodexBSiempreAlguien.alcanza
#print axioms CodexBSiempreAlguien.siempre
#print axioms CodexBSiempreAlguien.no_vacia

