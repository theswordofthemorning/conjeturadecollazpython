import CodexBCompaneroDeCadaPadre

/- Codex B · Se mueve el índice del compañero pequeño por múltiplos
   de 3^29. Es la misma traslación para los 6800 posibles padres del
   compañero grande. Éste se queda en la subfamilia aislada. -/
namespace CodexBTrasladoDeVeintinueve
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBArranque (P Padre)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSubfamiliaPorPadre (parte padre)
open CodexBCompaneroDeCadaPadre (fija llegada)
open CodexBParejasDeSubfamilias (primero pareja orden)
open CodexBRedPorPrimerCorte (sigue separa)
open CodexBVentanaPorCortes (visto contiene)
open CodexBRedAmpliada (via)
open CodexBUmbralDeVentanas (despues)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z w d k r c i : ℕ}

def X (x n : ℕ) := x+589824*(3^29*n)
def b (y d : ℕ) := 30-peso (28+d) y
def Y (y d n : ℕ) := y+589824*(2^(27+d)*3^b y d*n)
def ajuste (y d n : ℕ) := 2^15*3^(2+b y d)*n

theorem exponente (a : peso 28 y≤16) (g : llegada x y d) :
    11≤b y d ∧ b y d+peso (28+d) y=30 ∧ 27≤b y d+peso 28 y := by
  have p := g.2.2.1
  unfold b
  rw [Cota.sumaPeso]
  omega

theorem forma (y d n : ℕ) : Y y d n=y+2^(28+d)*ajuste y d n := by
  unfold Y ajuste
  rw [pow_add,pow_add,pow_add]
  ring

theorem movido (p : viajero x) (n : ℕ) :
    viajero (X x n) ∧ T (X x n)=T x+2^15*3^32*n := by
  refine ⟨by rw [viajero,X,Nat.add_mul_mod_self_left];exact p,?_⟩
  have u := (primero p 0).1
  unfold X
  have t := CodexBNudoDeV.cuatro (CodexBEncuentroDieciseis.en p)
  conv => lhs;rw [T,ite_eq_right (by omega)]
  omega

theorem lado (q : parte r c y) (l : 11≤b y d) (n : ℕ) : parte r c (Y y d n) := by
  have t : CodexBUnaSubfamiliaPorPadre.paso ∣ 2^(27+d)*3^b y d :=
    Nat.mul_dvd_mul (pow_dvd_pow 2 (by omega : 12≤27+d)) (pow_dvd_pow 3 (by omega : 2≤b y d))
  obtain ⟨m,e⟩ := t
  obtain ⟨u,h⟩ := q
  refine ⟨u+m*n,?_⟩
  rw [Y,e,h]
  unfold P
  ring

theorem final (p : viajero x) (a : peso 28 y≤16) (g : llegada x y d) (n : ℕ) :
    iterar (28+d) (Y y d n)=T (X x n) := by
  have h := (exponente a g).2.1
  have v : iterar (28+d) y=T x := by rw [sumar];exact g.2.2.2.2
  rw [forma,(alzar _ _ _).1,v,(movido p n).2,ajuste,←mul_assoc,mul_left_comm (3^_),←pow_add,
    show peso (28+d) y+(2+b y d)=32 by omega]

theorem preserva (_p : viajero y) (q : viajero w) (l : 0<k)
    (e : iterar k y ≡ iterar k w [MOD 2^16*3^29])
    (m : visto 44 (iterar k y)) : visto 44 (iterar k w) := by
  by_contra h
  exact (CodexBRetrocesoDeUnaClase.libre_iff.mp
    (CodexBPeriodoDeReserva.corte e.symm
      ⟨despues q l,CodexBRetrocesoDeUnaClase.libre_iff.mpr h⟩).2) m

theorem dentro (g : llegada x y d) (a : peso 28 y≤16) (h : i<d) (n : ℕ) :
    iterar (28+i) y ≡ iterar (28+i) (Y y d n) [MOD 2^16*3^29] := by
  have u := (exponente a g).2.2
  let j := d-i
  have l : 28+d=28+i+j := by unfold j;omega
  have t : 2^16*3^29∣3^peso (28+i) y*(2^j*ajuste y d n) := by
    have e : 16≤j+15 := by unfold j;omega
    have r : 29≤peso (28+i) y+(2+b y d) := by rw [Cota.sumaPeso];omega
    have f := Nat.mul_dvd_mul (pow_dvd_pow 2 e) (pow_dvd_pow 3 r)
    apply f.trans
    refine ⟨n,?_⟩
    rw [ajuste,pow_add 2,pow_add 3 (peso _ _)]
    ring
  rw [forma,l,pow_add 2,mul_assoc,(alzar _ _ _).1]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rwa [Nat.add_sub_cancel_left])

theorem ruta (p : Padre r) (f : fija r c) (q : parte r c y) (g : llegada x y d) (n : ℕ) :
    sigue (visto 44) (Y y d n) (28+d) := by
  have a := f.2 _ q
  have h := via (padre p (lado q (exponente a g).1 n))
  rw [separa]
  refine ⟨contiene h (by decide),fun i l=>?_⟩
  rw [←sumar]
  apply preserva (via (padre p q)) h (by omega) (dentro g a l n)
  rw [sumar]
  exact g.2.2.2.1 _ l

end CodexBTrasladoDeVeintinueve
#print axioms CodexBTrasladoDeVeintinueve.exponente
#print axioms CodexBTrasladoDeVeintinueve.movido
#print axioms CodexBTrasladoDeVeintinueve.lado
#print axioms CodexBTrasladoDeVeintinueve.final
#print axioms CodexBTrasladoDeVeintinueve.ruta
