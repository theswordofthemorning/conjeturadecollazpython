/- Un test finito en una sola altura por longitud. Se exige cada longitud. -/
import CertificadoPotencia
namespace VerticePotencia
open Salidas Copa PruebaM

def Ventana (b h : Nat) := ∀ x, 1≤x → x≤b →
  iterar (h+h.log2) (2^h+1)=iterar (h+h.log2) (2^h+x)

def VentanaZ (b h : Nat) := ∀ x, 1≤x → x≤b →
  iterar (h+h.log2) (Z (2^(h-2)+1))=iterar (h+h.log2) (Z (2^(h-2)+x))

theorem elegir {x p w : Nat → Nat} {b : Nat} (hw : Fijo w)
    (hx : ∀ i, i≤b → Llega (x i)) (c : Nat) :
    ∃ h, 128≤h ∧ c≤h ∧ bloque x p w h h.log2 b := by
  obtain ⟨H,m,he⟩ := progresiones hw p b hx
  let t := 128+c+2^(m+3)
  let h := H+4*(2^m*t)
  have hu : t≤2^m*t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hh : 128+c+2^(m+3)≤h := by unfold h t at *; omega
  have hp := Nat.two_pow_pos (m+3)
  have hl : m+3≤h.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  refine ⟨h,by omega,by omega,fun i hi => ?_⟩
  exact plazo (by omega : h+(m+3)≤h+h.log2) _ (he t i hi)

theorem alturas {b : Nat} (hb : 1≤b) (hc : ∀ x, 1≤x → x≤b → Llega x) (c : Nat) :
    ∃ h, 128≤h ∧ c≤h ∧ Ventana b h := by
  obtain ⟨h,hh,hl,he⟩ := elegir (x:=fun i => i+1) (p:=fun _ => 0) (b:=b-1) unos
    (fun i _ => hc (i+1) (by omega) (by omega)) c
  refine ⟨h,hh,hl,fun x hx hu => ?_⟩
  have hv := he (x-1) (by omega)
  simpa only [Nat.sub_add_cancel hx,Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.add_comm] using hv.symm

theorem alturas_z {b : Nat} (hb : 1≤b) (hm : ∀ x, 1≤x → x≤b → Llega (M x)) (c : Nat) :
    ∃ h, 128≤h ∧ c≤h ∧ VentanaZ b h := by
  obtain ⟨h,hh,hl,he⟩ := elegir (x:=fun i => Z (i+1)) (p:=fun i => i+1) (b:=b-1) nueves
    (fun i _ => (salida _).mp (hm (i+1) (by omega) (by omega))) c
  refine ⟨h,hh,hl,fun x hx hu => ?_⟩
  rw [subir_z (by omega),subir_z (by omega)]
  have hv := he (x-1) (by omega)
  simpa only [Nat.sub_add_cancel hx,Nat.zero_add] using hv.symm

theorem finito {b : Nat} (hb : 1≤b) :
    (∀ x, 1≤x → x≤b → Llega x) ↔ ∃ h, 128≤h ∧ b≤h ∧ Ventana b h := by
  refine ⟨fun h => alturas hb h b,?_⟩
  rintro ⟨h,hh,hu,he⟩ x hx hl
  exact (certificar hh hx (by omega) (he x hx hl)).llega

theorem finito_z {b : Nat} (hb : 1≤b) :
    (∀ x, 1≤x → x≤b → Llega (M x)) ↔ ∃ h, 128≤h ∧ VentanaZ b h := by
  constructor
  · intro hm
    obtain ⟨h,hh,_,he⟩ := alturas_z hb hm 0
    exact ⟨h,hh,he⟩
  rintro ⟨h,hh,he⟩ x hx hl
  exact (certificar_z hh hx (he x hx hl)).llega

theorem collatz : CotaRama.Ley ↔ ∀ b, 1≤b → ∃ h, 128≤h ∧ b≤h ∧ Ventana b h := by
  constructor
  · exact fun hc _ hb => (finito hb).mp (fun x hx _ => hc x hx)
  intro h x hx
  obtain ⟨i,hi,hl,he⟩ := h x hx
  exact (certificar hi hx hl (he x hx (Nat.le_refl _))).llega

theorem mersenne : Mersenne ↔ ∀ b, 1≤b → ∃ h, 128≤h ∧ VentanaZ b h := by
  constructor
  · exact fun hm _ hb => (finito_z hb).mp (fun x hx _ => hm x hx)
  intro h n hn
  obtain ⟨i,hi,he⟩ := h n hn
  exact (certificar_z hi hn (he n hn (Nat.le_refl _))).llega

#print axioms finito
#print axioms finito_z
#print axioms elegir
#print axioms alturas
#print axioms alturas_z
#print axioms collatz
#print axioms mersenne
end VerticePotencia
