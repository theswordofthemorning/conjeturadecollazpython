/- Umbral para cualquier orden r que no rebase A. La posición g*u
   salta u filas, con u coprimo con r. -/
import FraccionesGiro
namespace Camaleonas
open Salidas

variable {n x g r u A T L U : ℕ}

theorem CicloPropio.rotacion (hc : CicloPropio n x) {h : ℕ} (hh : 0<h) (ht : h<n) :
    Rotacion n x (iterar h x) :=
  ⟨hh.trans ht,hc.vuelta,⟨h,rfl⟩,(hc.minimo h hh ht).symm⟩

def CotaOrden (g r u x T : ℕ) := r*T≤desacuerdos (g*r) x (iterar (g*u) x)

theorem por_orden (hV : Verificacion71) (hR : CotaRhin)
    (hc : CicloPropio (g*r) x) (hu : 0<u) (hur : u<r) (hcop : r.Coprime u)
    (he : EscalaGiro L U) (hra : r≤A) (ht : 0<T) (hu' : A*T-1≤U)
    (hf : A*plazoD (15*(L+1)+(A+1)/2*siguienteAncho ((A*T-1)/2)) (T-1)<2^L) :
    CotaOrden g r u x T := by
  have hn := hc.largo
  have hg : 0<g := Nat.pos_of_mul_pos_right (by omega : 0<g*r)
  have hr := hc.rotacion (Nat.mul_pos hg hu) (Nat.mul_lt_mul_of_pos_left hur hg)
  unfold CotaOrden
  by_contra! hh
  have hs : desacuerdos (g*r) x (iterar (g*u) x)≤A*T-1 := by
    have := Nat.mul_le_mul_right T hra
    omega
  have hl := he.desde_fase hV hr hc.positivo hc.fuera (hs.trans hu')
  have hb := (Nat.le_log2 hr.longitud.ne').mpr hl
  let c := (A+1)/2*siguienteAncho ((A*T-1)/2)
  let f := fun l => A*plazoD (15*(l+1)+c) (T-1)
  have hw : f (g*r).log2<2^(g*r).log2 := by
    apply duplicar_escala hf _ hb
    intro j
    dsimp [f]
    rw [mul_left_comm 2 A]
    apply Nat.mul_le_mul_left
    apply le_trans _ (plazo_doble _ _)
    exact plazo_mono (by omega) le_rfl
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hd,hd'⟩ := girar_par hr i hi.le
  have hm' := minimo_por_rhin hR hn (PasoGiro.iterado_positivo hc.positivo i) hd.vuelta hm
  have ha := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=g*r)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm ((g*r).log2+1)] at ha
  have hq := (Nat.pow_le_pow_right (by decide : 0<3)
    (Nat.div_le_div_right (hd'.le.trans hs))).trans (crece_ancho ((A*T-1)/2))
  have hp := plazo_orden (u:=u) hd (by rw [←sumar,add_comm,sumar]) hcop hq (hm'.trans_lt ha)
  rw [hd'] at hp
  have hv := (Nat.div_lt_iff_lt_mul (hu.trans hur)).mpr (by rwa [mul_comm T r] :
    desacuerdos (g*r) x (iterar (g*u) x)<T*r)
  have hi' : g<plazoD (15*((g*r).log2+1)+c) (T-1) :=
    hp.trans_le (plazo_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) (by omega))
  have hz : g*r<f (g*r).log2 := by
    conv => lhs; rw [mul_comm g]
    exact (Nat.mul_lt_mul_of_pos_left hi' (hu.trans hur)).trans_le (Nat.mul_le_mul_right _ hra)
  exact Nat.not_lt_of_le (Nat.log2_self_le hr.longitud.ne') (hz.trans hw)

#print axioms por_orden
end Camaleonas
