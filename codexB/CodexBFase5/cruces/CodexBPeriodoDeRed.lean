import CodexBRectasDeRed

/- Codex B · Cada reducción certifica toda una subfamilia. La
   condición de ser mínimo de la componente de estas piezas se
   decide en un único corte común de los 6800 padres. -/
namespace CodexBPeriodoDeRed
open CodexBTextoDeUves CodexBFilasDeLectura CodexBSignoDeLasRamas
open CodexBRedDeOmar CodexBArranque CodexBRectasDeRed CodexBSesentaYSiete
variable {x y z w r t u b a : ℕ} {L K : List Pieza}

def D : ℕ := 2^98*3^67
def Periodo (d : ℕ) := ∀ r, Padre r → ∀ t, Minima (P r t) ↔ Minima (P r (t+d))

theorem traslada (p : lee L x z) (q : lee K y z) (l : y<x)
    (i : largo L≤9) (j : largo K≤9) (k : total K≤total L+b)
    (e : x ≡ w [MOD inicio L*3^b]) :
    ∃ v s, v<w ∧ lee L w s ∧ lee K v s ∧ CodexBCincoDescartes.Descarta w v := by
  obtain ⟨s,h,c⟩ := adelante p e
  have f : fin K ∣ fin L*3^b := by
    rw [fin,fin,mul_assoc,←pow_add]
    exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ k)
  obtain ⟨v,g⟩ := atras q (c.of_dvd f)
  have t := (compara_ramas g h j i).mpr ((compara_ramas q p j i).mp l)
  exact ⟨v,s,t,h,g,CodexBRedDeOmar.descarta
    ⟨s,_,_,CodexBRutaAbierta.abre h,CodexBRutaAbierta.abre g⟩ t⟩

theorem subfamilia (p : lee L (P r t) z) (q : lee K y z) (l : y<P r t)
    (i : largo L≤9) (j : largo K≤9)
    (e : t ≡ u [MOD 2^(14*largo L)*3^(total K-total L)]) :
    ∃ v s, v<P r u ∧ lee L (P r u) s ∧ lee K v s ∧ CodexBCincoDescartes.Descarta (P r u) v := by
  apply traslada p q l i j (b:=total K-total L) (by omega)
  rw [inicio,mul_assoc,P,P]
  exact (e.mul_left' _).add_left _

theorem pasa (h : ¬Minima x) (e : x ≡ w [MOD 589824*D]) : ¬Minima w := by
  obtain ⟨y,z,L,K,l,p,q,i,j,k⟩ := criterio.mp h
  have m : inicio L*3^67 ∣ 589824*D := by
    rw [inicio,D,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega : 14*largo L≤98)) (3^67))
  obtain ⟨v,s,f,g,c,_⟩ := traslada p q l (by omega) j k (e.of_dvd m)
  exact criterio.mpr ⟨v,s,L,K,f,g,c,i,j,k⟩

theorem congruente (e : t ≡ u [MOD D]) (r : ℕ) : Minima (P r t) ↔ Minima (P r u) := by
  have c : P r t ≡ P r u [MOD 589824*D] := (e.mul_left' _).add_left _
  exact not_iff_not.mp ⟨fun h=>pasa h c,fun h=>pasa h c.symm⟩

theorem periodo : Periodo D := by
  intro r _ t
  apply congruente
  exact (Nat.add_mod_right t D).symm

theorem reduce (r t : ℕ) : Minima (P r t) ↔ Minima (P r (t%D)) :=
  congruente (Nat.mod_mod t D).symm r

end CodexBPeriodoDeRed
#print axioms CodexBPeriodoDeRed.subfamilia
#print axioms CodexBPeriodoDeRed.congruente
#print axioms CodexBPeriodoDeRed.periodo
#print axioms CodexBPeriodoDeRed.reduce
