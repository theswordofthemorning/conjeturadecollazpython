import CodexBAvocetasCuantasColumnasTieneUnResto

/- Codex B · R985 · Avocetas. La lista de un resto incluye una primera pareja que ningún plazo reúne si la altura tiene una terna de la marca viva en ese prefijo. -/
namespace CodexBAvocetasUnTestEnUnSoloResto
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElCambioQueSeElige (par interior activa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta inversa)
open CodexBAvocetasElRestoQueSobrevive (En Viva)
open CodexBAvocetasTodoRestoEnCadaAlturaGrande (simultaneas)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasElAmarreHastaVeinteVecesD (criterio)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasCertificado (lectura)
open IgualdadIdentitaria (Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ}
open CodexBAvocetasLasColumnasDeUnSoloResto (residuo columna resto unico unidad cabe)
open CodexBAvocetasCuantasColumnasTieneUnResto (total unicas coloca)
variable {P : ℕ → ℕ → ℕ → Bool}
def prueba (P : ℕ → ℕ → ℕ → Bool) (a l t q : ℕ) :=
  (List.range (t+1)).all fun j=>
    (List.range (2*3^j)).all fun i=>P (3^(l+t)) q (columna a l t j i)

theorem lee (P : ℕ → ℕ → ℕ → Bool) (a l t q : ℕ) : prueba P a l t q=true ↔
    ∀ j≤t, ∀ i<2*3^j, P (3^(l+t)) q (columna a l t j i)=true := by
  simp only [prueba,List.all_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem pasa (v : 0<l) (p : a%3≠0) (h : tablero (3^(l+t)) q=true) :
    prueba dos a l t q=true := by
  apply (lee ..).mpr
  intro j b i z
  obtain ⟨r,s⟩ := cabe v p b z
  exact (dos_pisos ..).mp h _ r s.le

theorem reduce (p : prueba dos a l t q=true) : prueba pareja a l t q=true := by
  apply (lee ..).mpr
  intro j b i z
  exact (Bool.and_eq_true_iff.mp ((lee ..).mp p j b i z)).1

theorem encuentra (v : 0<l) (h : Viva (marca 1) a l (l+t)) :
    ∃ j≤t, ∃ i<2*3^j, ∀ q, pareja (3^(l+t)) q (columna a l t j i)=false := by
  obtain ⟨s,k,z,w,u,p,e⟩ := h
  have d : 3∣3^k := dvd_pow_self _ (by omega)
  obtain ⟨r,b,_⟩ := interior d p.1
  have m : par (3^k) z≡z [MOD 3^k] := by
    unfold par
    split
    · exact Nat.ModEq.refl _
    exact (show z-3^k+3^k≡z-3^k [MOD 3^k] from Nat.add_mod_right _ _).symm.trans
      (by rw [Nat.sub_add_cancel (by omega : 3^k≤z)])
  have c := ((m.of_dvd (pow_dvd_pow _ u)).mul_left (2^s)).trans e
  obtain ⟨j,x,i,y,g⟩ := coloca u w b c
  refine ⟨j,x,i,y,fun q=>?_⟩
  rw [g]
  apply Bool.eq_false_iff.mpr
  intro f
  apply excluye (conserva 1) (w:=l+t) (x:=3^s*par (3^k) z) _ q ((lectura ..).mp f)
  rw [CodexBAvocetasDosRamasRecuperanDocePisos.Cambio,←w,pow_add]
  refine ⟨by positivity,?_,?_⟩
  · exact (Nat.mul_le_mul_left (3^s) b.le).trans_eq (by ring)
  rw [←mul_add]
  exact activa d p

end CodexBAvocetasUnTestEnUnSoloResto
#print axioms CodexBAvocetasUnTestEnUnSoloResto.lee
#print axioms CodexBAvocetasUnTestEnUnSoloResto.pasa
#print axioms CodexBAvocetasUnTestEnUnSoloResto.reduce
#print axioms CodexBAvocetasUnTestEnUnSoloResto.encuentra
