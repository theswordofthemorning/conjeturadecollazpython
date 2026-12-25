import CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles

/- Codex B · R2113 · Avocetas. Si el reloj usa demasiados impares
se recorta a un sufijo que consume exactamente los tritos disponibles.
La comparación corta prohíbe incluso este último caso. -/
namespace CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos)
open CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles (Cabe excluye)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor necesaria)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro por_esquinas)

variable {n y d k D K U P : ℕ}

theorem sufijo (h : P≤peso k y) :
    ∃t≤k,∃z,iterar t z=iterar k y ∧ peso t z=P := by
  induction k generalizing y with
  | zero =>
    have r : P=0 := Nat.eq_zero_of_le_zero h
    exact ⟨0,le_rfl,y,rfl,r.symm⟩
  | succ k ih =>
    by_cases a : P=peso (k+1) y
    · exact ⟨k+1,le_rfl,y,rfl,a.symm⟩
    have e : peso (k+1) y=peso 1 y+peso k (T y) := by
      rw [Nat.add_comm k,Cota.sumaPeso]
      rfl
    have b : peso 1 y≤1 := CodexBAvocetasDosRazones.pocos ..
    obtain ⟨t,u,z,g,w⟩ := ih (y:=T y) (by omega)
    exact ⟨t,by omega,z,g,w⟩

theorem dentro (h : Mejor n d k) (b : 2^k<2^d*3^U) : ∃t≤k,Cabe n d t U := by
  obtain ⟨y,e,w⟩ := h
  by_cases p : peso k y≤peso d n+U
  · exact ⟨k,le_rfl,y,e,p,w⟩
  obtain ⟨t,a,z,g,r⟩ := sufijo (le_of_not_ge p)
  refine ⟨t,a,z,g.trans e,r.le,.inl ?_⟩
  rw [r,pow_add,mul_comm (3^peso d n) (3^U),←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.pow_le_pow_right (by decide) a).trans_lt b)
    (by positivity)

theorem pared (v : Huecos n D U) (b : 2^K<3^U)
    (l : borde (max D K)<n) : ¬Dentro n D K := by
  intro h
  obtain ⟨d,a,k,t,p⟩ := (por_esquinas ..).mp h
  have g := necesaria l (a.trans (le_max_left ..)) (t.trans (le_max_right ..)) p
  have z : 2^k<2^d*3^U := ((Nat.pow_le_pow_right (by decide) t).trans_lt b).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨j,_,q⟩ := dentro g z
  exact excluye a v q

end CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos
#print axioms CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos.sufijo
#print axioms CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos.dentro
#print axioms CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos.pared
