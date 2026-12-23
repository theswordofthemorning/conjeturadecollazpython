import CodexBNudoCorto
import CodexBAlturaGarner

/- Codex B · Tiempo, altura y brazo par en un enlace de 28 bits.
   La cota sobre el máximo se usa sólo para excluir una vuelta
   larga al mismo punto. -/
namespace CodexBPasoVeintiocho
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBPadresAltos
open CodexBTramosAltos CodexBUltimoBrazo CodexBCincoPuertas CodexBNudoCorto
open CodexBNudoDeV (En origen cuatro)
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y z d r s q : ℕ}

structure Via (d x y : ℕ) : Prop where
  orden : x<y
  impar : y%2=1
  alto : Alto x (V y) (d+1)
  brazo : camino d x=2*V y

structure Corto (d x y : ℕ) : Prop extends Via d x y where
  largo : 0<d ∧ d≤51
  gana : 6*V x≤5*V y
  techo : Tope x (d+1) (2^29*V y)

theorem pasos (c : validaPuerta q (V s%27)) (m : Por r s q x y) :
    peso 28 x=peso 16 r+8 ∧ iterar 27 x=2*V y ∧ peso 27 x=peso 28 x ∧
    ∀ i, 0 < i → i≤28 → x < iterar i x := by
  obtain ⟨j,f⟩ := m.2.2.1
  have a := levanta c j
  have w : peso 16 x=peso 16 r := by rw [origen m.1,traslada _ le_rfl]
  have k : iterar 27 x%2=0 := by rw [show 27=16+11 by decide,sumar,f,a.2.2]
  refine ⟨by rw [show 28=16+12 by decide,Cota.sumaPeso,f,a.2.1,w],?_,?_,?_⟩
  · have e := m.2.2.2
    rw [show 28=27+1 by decide,sumar,iterar,iterar,T,ite_eq_left k] at e
    omega
  · rw [show 28=27+1 by decide,CodexBImparesDistintos.peso_uno 27,k,add_zero]
  have g := mayor (todas m.1.1) (CodexBTachaPadres.padres.2 _ m.1.1).1 (x/589824)
  rw [←origen m.1] at g
  intro i l u
  by_cases b : i≤16
  · exact g.1 _ l b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 16 ≤ i by omega)
  rw [sumar,f]
  exact alto c (g.2.trans_eq f) (by omega) (by omega)

theorem gana (m : En r x) (n : En s y) (a : peso 28 x=peso 16 r+8)
    (b : iterar 28 x=V y) : x<y ∧ 4*V x≤3*V y := by
  have u := (ancho m).1
  have g : 3^19*x≤2^28*V y := by
    rw [←b]
    exact (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide)
      (by omega : 19≤peso 28 x))).trans (BasesPadres.cota _ _)
  have := cuatro m
  have := cuatro n
  rw [V] at g
  rw [V,V]
  omega

theorem corto_por (c : validaPuerta q (V s%27)) (m : Por r s q x y) :
    Corto (28+h r) x y := by
  obtain ⟨a,b,l,u⟩ := pasos c m
  obtain ⟨p,v⟩ := gana m.1 m.2.1 a m.2.2.2
  have j : 28+h r+1=28+peso 28 x := by rw [h,a];omega
  have t : 28+h r=27+peso 27 x := by omega
  have e : y%2=1 := by have := cuatro m.2.1;omega
  refine ⟨⟨p,e,⟨by rw [j,CodexBUveReal.atajo,m.2.2.2],?_⟩,
    by rw [t,CodexBUveReal.atajo,b]⟩,by rw [h];have := ancho m.1;omega,by omega,?_⟩
  · intro i li ui
    rw [j] at ui
    obtain ⟨o,w,z,f⟩ := clasica li ui
    have := u o w z
    omega
  intro i hi
  have f : x≤V y := by rw [V];omega
  by_cases g : i=0
  · rw [g,camino];omega
  rw [j] at hi
  obtain ⟨o,_,z,t0⟩ := clasica (by omega) hi
  have d : iterar o x≤2^28*V y :=
    (bruto _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) z) f)
  omega

theorem corto (m : Nudo r s x y) : Corto (28+h r) x y := corto_por (cinco m.2.1.1) m

end CodexBPasoVeintiocho
#print axioms CodexBPasoVeintiocho.pasos
#print axioms CodexBPasoVeintiocho.gana
#print axioms CodexBPasoVeintiocho.corto_por
#print axioms CodexBPasoVeintiocho.corto
