import CodexBCalendarioDeLaPrimeraPareja

/- Codex B · R282. En un acuerdo de dos copias con separación d,
   la cantidad de cifras distintas de 3 en d posiciones se conserva.
   Sólo ellas pueden subir. Su última aparición fija los tipos. -/
namespace CodexBCuantasCifrasPuedenSubir
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo)
open CodexBPalabrasDeCincoLetras (mantiene cotas tiempo)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBFinDeLosTres (al_leer baja)
open CodexBCincoLetras (de_sitio)
open CodexBRetornoDeLetras (sitio)
open CodexBCuatroCifrasHastaUnaAltura (corta_racha corre)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n h i d : ℕ}
set_option maxHeartbeats 1650000

noncomputable def marca (x i : ℕ) : ℕ := if cifra (U^[i] x)=3 then 0 else 1
noncomputable def subidas (x d : ℕ) : ℕ := suma (marca x) 0 d

theorem cota (x d : ℕ) : subidas x d≤d := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    unfold subidas at *
    rw [suma]
    unfold marca at *
    split <;> omega

theorem altura (p : Sitio x) (l : x<2^h) (d : ℕ) : U^[d] x<2^(h+subidas x d) := by
  induction d with
  | zero => exact l
  | succ d ih =>
    have k := CodexBCuatroPasosDeUve.maximo (mantiene p d)
    unfold subidas at *
    rw [Function.iterate_succ_apply',suma,zero_add,show marca x d=
      (if cifra (U^[d] x)=3 then 0 else 1) from rfl,←add_assoc]
    split
    · rename_i e
      have := baja (mantiene p d) e
      rw [add_zero]
      omega
    rw [pow_succ]
    omega

theorem gira (g : Igual x (U^[d] x) h) :
    subidas x d=suma (marca x) h d := by
  apply Eq.symm
  apply traslada (i:=0) (n:=h) _ (Nat.zero_le h) (by omega)
  intro k r
  unfold marca
  simp only [zero_add]
  rw [g k r,←Function.iterate_add_apply,add_comm k d]

theorem indice (x h d : ℕ) (p : 0<suma (marca x) h d) :
    ∃ i, h ≤ i ∧ i<h+d ∧ h+suma (marca x) h d ≤ i+1 ∧ cifra (U^[i] x)≠3 := by
  have a (e : ℕ) : suma (marca x) h e≤e := by
    induction e with
    | zero => exact le_refl _
    | succ e ih =>
      rw [suma]
      unfold marca at *
      split <;> omega
  induction d with
  | zero => rw [suma] at p;omega
  | succ d ih =>
    rw [suma] at p ⊢
    by_cases e : cifra (U^[h+d] x)=3
    · have l : marca x (h+d)=0 := ite_eq_left e
      rw [l,add_zero] at p ⊢
      obtain ⟨i,b,c,t,v⟩ := ih p
      exact ⟨i,b,by omega,t,v⟩
    exact ⟨h+d,by omega,by omega,by have := a (d+1);rw [suma] at this;omega,e⟩

theorem positiva (x h d : ℕ) (g : ∃ i, h ≤ i ∧ i<h+d ∧ cifra (U^[i] x)≠3) :
    0<suma (marca x) h d := by
  obtain ⟨i,l,a,b⟩ := g
  induction d with
  | zero => omega
  | succ d ih =>
    rw [suma]
    rcases lt_or_eq_of_le (by omega : i≤h+d) with t|rfl
    · have := ih t; omega
    have : marca x (h+d)=1 := ite_eq_right b
    omega

theorem ultimo (p : Sitio x) (l : x<2^h) (a : 0<d)
    (g : Igual x (U^[d] x) h) :
    ∃ i, h ≤ i ∧ i<h+d ∧ h+subidas x d ≤ i+1 ∧ cifra (U^[i] x)≠3 := by
  obtain ⟨r,t,e⟩ := corta_racha p l
  rw [gira g]
  exact indice x h d (positiva x h d (corre a g t e))

end CodexBCuantasCifrasPuedenSubir
#print axioms CodexBCuantasCifrasPuedenSubir.cota
#print axioms CodexBCuantasCifrasPuedenSubir.altura
#print axioms CodexBCuantasCifrasPuedenSubir.gira
#print axioms CodexBCuantasCifrasPuedenSubir.indice
#print axioms CodexBCuantasCifrasPuedenSubir.positiva
#print axioms CodexBCuantasCifrasPuedenSubir.ultimo

