/- Una familia de siete salidas idénticas retira la cola de cada rama de Q. -/
import SegundaImagen
namespace CorteQ
open Salidas Copa SieteRelojes Fuego Banda Segunda

def b := 76734682
def inicio (t : Nat) := 2^126*(243*t)-b

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem tabla : huella 126 b=(1,63) ∧ ∀ j : Fin 7,
    huella 126 (origen b (j.val+1))=(1,70-2*(j.val+1)) := by decide +kernel

theorem suma {t : Nat} (ht : 0<t) : inicio t+b=2^126*(243*t) := by
  unfold inicio b
  apply Nat.sub_add_cancel
  omega

theorem superficie {t : Nat} (ht : 0<t) :
    81∣4*inicio t+1 ∧ ¬243∣4*inicio t+1 := by
  have := suma ht
  unfold b at *
  omega

theorem salidas {t d : Nat} (ht : 0<t) (hd : 1≤d) (hu : d≤7) :
    iterar 126 (inicio t)=3^68*t-1 ∧
    iterar 126 (destino (inicio t) d)=3^75*t-1 := by
  have hf := tabla.2 ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hf
  have ha := datos tabla.1 _ _ (suma ht)
  have hc := visitante (d:=d) (datos hf) (Fuego.forma (h:=b) (by decide)) (by decide) (suma ht)
  rw [show 70-2*d+2*d=70 by omega] at hc
  constructor <;> omega

theorem reduccion {t : Nat} (ht : 0<t) :
    Acierto (inicio t) ↔ CotaRama.Une 7 (3^68*t) := by
  have h (d : Nat) (hd : 1≤d) (hu : d≤7) :
      Junta (inicio t) (destino (inicio t) d) ↔ CotaRama.Une 7 (3^68*t) := by
    obtain ⟨ha,hb⟩ := salidas ht hd hu
    unfold CotaRama.Une
    rw [←Nat.mul_assoc,←Nat.pow_add]
    rw [show 7+68=75 by decide]
    apply Alturas.tramo
    · exact ⟨126,0,ha⟩
    · exact ⟨126,0,hb⟩
  constructor
  · rintro ⟨d,hd,hu,he⟩
    exact (h d hd hu).mp he
  exact fun he => ⟨1,by decide,by decide,(h 1 (by decide) (by decide)).mpr he⟩

def Superficie := ∀ x, 81∣4*x+1 → ¬243∣4*x+1 → Acierto x

theorem fondo (h : Superficie) (x : Nat) (hx : 3^68 ∣ 4*x+1) :
    Junta x (destino x 4) := by
  obtain ⟨t,ht⟩ := hx
  have ht' : 0<t := Nat.pos_of_ne_zero (by intro hh; rw [hh,Nat.mul_zero] at ht; omega)
  have hs := superficie ht'
  have he := (reduccion ht').mp (h _ hs.1 hs.2)
  rw [←ht,CotaRama.reducir] at he
  exact he

def Primeras := ∀ x, 81∣4*x+1 → ¬3^68∣4*x+1 → Acierto x

theorem criterio : CotaRama.Ley ↔ Primeras := by
  constructor
  · intro h x hx _
    have he := Segunda.criterio.mp h (x/81)
    rwa [show Q (x/81)=x by unfold Q; omega] at he
  intro h
  have hs : Superficie := fun x hx hu => h x hx
    (fun hd => hu (Nat.dvd_trans (by decide : 243∣3^68) hd))
  apply Segunda.criterio.mpr
  intro k
  by_cases hk : 3^68∣4*Q k+1
  · exact ⟨4,by decide,by decide,fondo hs _ hk⟩
  exact h _ (by unfold Q; omega) hk

#print axioms tabla
#print axioms reduccion
#print axioms fondo
#print axioms criterio

theorem desde_raiz (k : Nat) : ∃ w i, w%9≠2 ∧ k=destino w i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k%9=2
    · obtain ⟨w,i,hw,he⟩ := ih (k/9) (by omega)
      exact ⟨w,i+1,hw,by rw [siguiente,←he]; omega⟩
    exact ⟨k,0,hk,(Dirigir.destino_cero k).symm⟩

theorem umbral {w i : Nat} (hw : w%9≠2) :
    3^68∣4*destino (Q w) i+1 ↔ 32≤i := by
  rw [escala,show 4*Q w+1=81*(4*w+1) by unfold Q; omega,Nat.mul_left_comm,
    show 3^68=81*9^32 by decide]
  constructor
  · intro hd
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) hd
    apply Nat.le_of_not_gt
    intro hi
    have ht : 9^(i+1)∣9^i*(4*w+1) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 9 hi) hh
    rw [Nat.pow_succ] at ht
    have he := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) ht
    omega
  intro hi
  exact Nat.mul_dvd_mul (Nat.dvd_refl 81)
    (Nat.dvd_trans (Nat.pow_dvd_pow 9 hi) (Nat.dvd_mul_right _ _))

theorem treinta_dos : CotaRama.Ley ↔
    ∀ w, w%9≠2 → ∀ i, i<32 → Acierto (destino (Q w) i) := by
  constructor
  · intro h w _ i _
    rw [Segunda.permanece]
    exact Segunda.criterio.mp h _
  intro h
  apply criterio.mpr
  intro x hx hu
  have he : x=Q (x/81) := by unfold Q; omega
  obtain ⟨w,i,hw,hk⟩ := desde_raiz (x/81)
  rw [hk,←Segunda.permanece] at he
  rw [he] at hu ⊢
  exact h w hw i (Nat.lt_of_not_ge (fun hi => hu ((umbral hw).mpr hi)))

#print axioms umbral
#print axioms treinta_dos
end CorteQ

namespace CorteQ
open Salidas SieteRelojes

theorem dos_finales (x : Nat) : iterar 2 (2187*(4*x+1)-1)=destino x 4 := by
  have hr := escala x 4
  rw [iterar,paso (4374*x+1093) (by omega),iterar,paso (destino x 4) (by omega)]
  rfl

theorem paso128 {x t d : Nat} (ht : 0<t) (hx : 4*x+1=3^68*t) (hd : 1≤d) (hu : d≤7) :
    iterar 128 (inicio t)=x ∧
    iterar 128 (destino (inicio t) d)=destino x 4 := by
  obtain ⟨ha,hb⟩ := salidas ht hd hu
  have hv : 3^75*t=2187*(4*x+1) := by rw [hx,←Nat.mul_assoc]
  rw [show 128=126+2 by decide,sumar,sumar,ha,hb,←hx,Nat.add_sub_cancel,hv]
  exact ⟨Copa.dobles 2 x,dos_finales x⟩

#print axioms paso128
end CorteQ
