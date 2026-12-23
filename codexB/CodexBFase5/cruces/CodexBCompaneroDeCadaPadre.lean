import CodexBAbundanciaPorPadre
import CodexBPeriodoDeReserva
import CodexBPaso

/- Codex B · Antes de elegir el origen en cada padre se reserva
   altura suficiente para que quede por encima del viajero dado.
   El número de impares a partir de 28 queda acotado por tres. -/
namespace CodexBCompaneroDeCadaPadre
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSubfamiliaPorPadre (parte sirve paso objetivo indice)
open CodexBRodeoDeLosCortes (prepara dobla)
open CodexBAisladoDeLasUves (aislado)
open CodexBPresupuestoDeRodeo (Via)
open CodexBParejasDeSubfamilias (primero)
open CodexBEntradaAislada (libre)
open CodexBRedPorPrimerCorte (sigue)
open CodexBVentanaPorCortes (visto)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r c x y n : ℕ}

def fija (r c : ℕ) :=
  sirve r c 4649046134 ∧ ∀ y, parte r c y → peso 28 y≤16

def llegada (x y d : ℕ) :=
  x<y ∧ d≤4649046198 ∧ peso d (iterar 28 y)≤3 ∧
  sigue (visto 44) (iterar 28 y) d ∧ iterar d (iterar 28 y)=T x

theorem base (p : Padre r) : ∃ c<paso, fija r c := by
  obtain ⟨t,q,g⟩ := objetivo p
  obtain ⟨x,h,_⟩ := g 1 (by decide)
  obtain ⟨c,l,b⟩ := indice p q.1 h
  refine ⟨c,l,⟨fun y a=>libre q ((b _).mpr a),?_⟩,?_⟩
  · intro z u
    obtain ⟨y,s,d⟩ := g _ u
    exact ⟨y,(b _).mp s,d⟩
  intro y a
  have v := ((b _).mpr a).2.2
  obtain ⟨j,e⟩ : 2^12∣iterar 16 y := Nat.dvd_of_mod_eq_zero v
  rw [show 28=16+12 by decide,Cota.sumaPeso,e,(CodexBPaso.quitar_pares _ _).2,add_zero]
  exact CodexBTrazo.cota _ _

theorem altura (j w : ℕ) : iterar j w≤2^peso j w*w := by
  induction j generalizing w with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have h : T w≤2^(w%2)*w := by
      rcases Nat.mod_two_eq_zero_or_one w with a|a
      · rw [T,ite_eq_left a,a,pow_zero];omega
      rw [T,ite_eq_right (by omega),a,pow_one];omega
    rw [iterar,peso,add_comm (w%2),pow_add,mul_assoc]
    exact (ih (T w)).trans (Nat.mul_le_mul_left _ h)

theorem sube (p : viajero x) :
    ∃ v, v%3≠0 ∧ 2^30*x<v ∧ Via v (T x) 64 1 := by
  have g := (primero p 0).1
  have u : T x%3≠0 := by omega
  obtain ⟨w,q,l,t,b⟩ := prepara u (by decide : 32≤7874256)
  exact ⟨_,CodexBPasoTernario.unidad _ q 32,by omega,(dobla q b le_rfl).une t⟩

theorem obtiene (f : fija r c) (p : viajero x) :
    ∃ y d, parte r c y ∧ llegada x y d := by
  obtain ⟨v,q,l,u⟩ := sube p
  obtain ⟨y,h,g⟩ := f.1.2 v q
  have s : x<y := by
    obtain ⟨j,_,_,b,w⟩ := g
    have t := (altura j (iterar 28 y)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) w)
        (CodexBSinRadioDeEncuentro.acota 28 y).2)
    rw [b] at t
    omega
  obtain ⟨d,b,a,e,r⟩ := g.une u
  exact ⟨y,d,h,s,b,r,a,e⟩

end CodexBCompaneroDeCadaPadre
#print axioms CodexBCompaneroDeCadaPadre.base
#print axioms CodexBCompaneroDeCadaPadre.altura
#print axioms CodexBCompaneroDeCadaPadre.obtiene
