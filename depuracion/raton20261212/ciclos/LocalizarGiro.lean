/- Si el giro tiene pocos desacuerdos, algún múltiplo pequeño del
   desplazamiento queda cerca de una vuelta entera. -/
import DensidadGiros
namespace Camaleonas
open Salidas Copa
variable {n x y h a S D U L Q : ℕ}

def anchoGiro (n a S : ℕ) := 15*(n.log2+1)+(a+1)/2*siguienteAncho (S/2)

def radioGiro (n a S : ℕ) := plazoD (anchoGiro n a S) (S/a)

theorem separar_por_rhin (hR : CotaRhin) (hn : 2≤n) (hp : 0<x)
    (hr : Rotacion n x y) (hh : iterar h x=y) (hs : desacuerdos n x y≤S)
    (he : Separados n h a D) (ha : 0<a) : D<radioGiro n a S := by
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hg,hd⟩ := girar_par hr i hi.le
  have hl := minimo_por_rhin hR hn (PasoGiro.iterado_positivo hp i) hg.vuelta hm
  have hb := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (n.log2+1)] at hb
  have hy : iterar h (iterar i x)=iterar i y := by rw [←sumar,add_comm,sumar,hh]
  have ht := hd.le.trans hs
  have hu := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right ht)).trans (crece_ancho (S/2))
  have hw := plazo_separado hg hy hu (hl.trans_lt hb) he ha
  exact hw.trans_le (plazo_mono le_rfl (Nat.div_le_div_right ht))

theorem radio_escalado (he : EscalaGiro L U) (hV : Verificacion71)
    (hr : Rotacion n x y) (hp : 0<x) (hm : ¬Llega x) (hs : desacuerdos n x y≤S)
    (hsu : S≤U)
    (hb : Q*plazoD (15*(L+1)+(a+1)/2*siguienteAncho (S/2)) (S/a)<2^L) :
    Q*radioGiro n a S<n := by
  have hn := he.desde_fase hV hr hp hm (hs.trans hsu)
  have hl := (Nat.le_log2 hr.longitud.ne').mpr hn
  let f := fun j => Q*plazoD (15*(j+1)+(a+1)/2*siguienteAncho (S/2)) (S/a)
  have hh : f n.log2<2^n.log2 := by
    apply duplicar_escala hb _ hl
    intro j
    dsimp [f]
    rw [mul_left_comm 2 Q]
    apply Nat.mul_le_mul_left
    apply le_trans _ (plazo_doble _ _)
    exact plazo_mono (by omega) le_rfl
  exact hh.trans_le (Nat.log2_self_le hr.longitud.ne')

def CercaMultiplo (n h t k B : ℕ) := t*h<k*n+B ∧ k*n<t*h+B

theorem aproximar_giro (hR : CotaRhin) (hn : 2≤n) (hp : 0<x)
    (hr : Rotacion n x y) (hh : iterar h x=y) (hs : desacuerdos n x y≤S)
    (ha : 2≤a) :
    ∃ t k, 0<t ∧ t<a ∧ CercaMultiplo n h t k (radioGiro n a S) := by
  by_contra! hf
  let B := radioGiro n a S
  have aux (t : ℕ) (ht : 0<t) (hta : t<a) : B≤t*h%n ∧ t*h%n+B≤n := by
    have h1 := hf t (t*h/n) ht hta
    have h2 := hf t (t*h/n+1) ht hta
    unfold CercaMultiplo at h1 h2
    rw [Nat.succ_mul] at h2
    have h3 := Nat.mod_add_div (t*h) n
    rw [mul_comm n] at h3
    have h4 := Nat.mod_lt (t*h) hr.longitud
    unfold B
    by_cases hz : radioGiro n a S=0 <;> omega
  have he : Separados n h a B := ⟨by have := aux 1 (by decide) (by omega); omega,aux⟩
  exact Nat.lt_irrefl B (separar_por_rhin hR hn hp hr hh hs he (by omega))

theorem retorno_corto (hR : CotaRhin) (hn : 2≤n) (hp : 0<x)
    (hr : Rotacion n x y) (hh : iterar h x=y) (hs : desacuerdos n x y≤S)
    (hS : 0<S) :
    ∃ t k, 0<t ∧ t≤S ∧ CercaMultiplo n h t k (anchoGiro n (S+1) S) := by
  obtain ⟨t,k,ht,hu,hc⟩ := aproximar_giro hR hn hp hr hh hs (by omega : 2≤S+1)
  rw [radioGiro,Nat.div_eq_of_lt (by omega : S<S+1),plazoD] at hc
  exact ⟨t,k,ht,by omega,hc⟩

#print axioms separar_por_rhin
#print axioms radio_escalado
#print axioms aproximar_giro
#print axioms retorno_corto
end Camaleonas
