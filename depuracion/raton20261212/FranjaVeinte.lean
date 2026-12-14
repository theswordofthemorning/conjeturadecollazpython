/- Recortar los parámetros de los cuatro puentes sin perder el mapa. -/
import VentanaVeinte
import BaseAlturas
namespace PuentesP
open Salidas Copa SieteRelojes Fuego Alturas SaltoTrece

def ancho (b : Nat) := if b=88 then 11 else if b=628 then 3 else 1

def Franja := ∀ b, b ∈ formas → ∀ t : Nat, 0<t → ¬2^(ancho b) ∣ t →
  Primero (Nucleo b t)

theorem giro {h p f g t : Nat} (ha : huella f h=(h,g)) (hp : h≤3^p) (ht : 0<t) :
    Junta (Sitio h p (2^f*t)) (Sitio h p (3^g*t)) := by
  have hs : Sitio h p (2^f*t)+h=2^f*(3^p*t) := by
    unfold Sitio
    rw [Nat.mul_left_comm (3^p)]
    exact Nat.sub_add_cancel (Nat.le_trans hp (Nat.le_trans
      (Nat.le_mul_of_pos_right _ ht) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))))
  have hh := datos ha _ _ hs
  rw [Nat.mul_left_comm (3^g)] at hh
  exact ⟨f,0,Nat.eq_sub_of_add_eq hh⟩

theorem por_altura {f g : Nat} (hf : 0<f) (P : Nat → Prop)
    (hb : ∀ t, 0<t → ¬2^f ∣ t → P t)
    (hs : ∀ t, 0<t → P (3^g*t) → P (2^f*t)) : ∀ t, 0<t → P t := by
  suffices ∀ n t, 0<t → ¬2^n ∣ t → P t by
    exact fun t ht => this t t ht (Nat.not_dvd_of_pos_of_lt ht Nat.lt_two_pow_self)
  intro n
  induction n with
  | zero => intro t _ he; exact False.elim (he (by simp))
  | succ n ih =>
    intro t ht he
    by_cases hd : 2^f ∣ t
    case neg => exact hb _ ht hd
    obtain ⟨u,rfl⟩ := hd
    have hu : 0<u := Nat.pos_of_ne_zero (by intro he; rw [he,Nat.mul_zero] at ht; omega)
    apply hs _ hu
    apply ih _ (Nat.mul_pos (Nat.pow_pos (by decide)) hu)
    intro h
    apply he
    rw [Nat.pow_succ']
    have hv : 3^g%2=1 := by rw [Nat.pow_mod]; simp
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (show 1≤f from hf))
      (Transporte.cancelar_impar n _ _ hv h)

theorem ambos {b p q : Nat} (hf : Franja) (ha : Fila b 54 p 1 q)
    (hb : ancho b=1) : ∀ t, 0<t → Junta (Sitio 1 p t) (Sitio 1 q t) := by
  apply por_altura (g:=1) (by decide : 0<1)
  · intro t ht hd
    exact (enlace ha ht).mp (hf b ha.2.2.2.1 t ht (by rwa [hb]))
  intro t ht h
  exact (tramo (giro (by decide : huella 1 1=(1,1)) (Nat.pow_pos (by decide)) ht)
    (giro (by decide : huella 1 1=(1,1)) (Nat.pow_pos (by decide)) ht)).mpr h

theorem mixto {b p h q f g : Nat} (hf : Franja) (hd : Dos)
    (ha : Fila b 54 p h q) (hb : ancho b=f) (hl : 0<f)
    (hp : 32≤p) (hq : h≤3^q) (hc : huella f h=(h,g)) :
    ∀ t, 0<t → Primero (Nucleo b t) := by
  apply por_altura (g:=g) hl
  · intro t ht hv
    exact hf b ha.2.2.2.1 t ht (by rwa [hb])
  intro t ht hx
  have he : huella f 1=(1,f) := by
    obtain ⟨_,_,_,hs,_⟩ := ha
    simp only [formas,List.mem_cons,List.not_mem_nil,or_false] at hs
    rw [← hb]
    rcases hs with rfl|rfl|rfl|rfl <;> decide
  have h1 := giro (p:=p) he (Nat.pow_pos (by decide)) ht
  have hu : Junta (Sitio 1 p (3^f*t)) (Sitio 1 p (3^g*t)) := by
    unfold Sitio
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
    exact TresUnos.trans (eje_dos hd (by omega) ht) (vuelta (eje_dos hd (by omega) ht))
  apply (enlace ha (Nat.mul_pos (Nat.pow_pos (by decide)) ht)).mpr
  exact (tramo (TresUnos.trans h1 hu) (giro hc hq ht)).mpr
    ((enlace ha (Nat.mul_pos (Nat.pow_pos (by decide)) ht)).mp hx)

theorem franja : Franja ↔ Cuatro := by
  refine ⟨?_,fun h b hb t ht _ => h b hb t ht⟩
  intro hf
  have hd : Dos := ⟨ambos hf (show Fila 16180 54 32 1 36 by decide +kernel) (by decide),
    ambos hf (show Fila 4894 54 43 1 36 by decide +kernel) (by decide)⟩
  intro b hb
  simp only [formas,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact fun t ht => (enlace (show Fila 4894 54 43 1 36 by decide +kernel) ht).mpr (hd.2 t ht)
  · exact fun t ht => (enlace (show Fila 16180 54 32 1 36 by decide +kernel) ht).mpr (hd.1 t ht)
  · exact mixto hf hd (f:=3) (g:=2) (show Fila 628 54 46 7 34 by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mixto hf hd (f:=11) (g:=7) (show Fila 88 54 50 61 37 by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms franja

def Corta (x : Nat) := ∃ b t i, b ∈ formas ∧ 0<t ∧ ¬2^(ancho b) ∣ t ∧
  i<2^48 ∧ x=destino (Nucleo b t) i

def Exceso (x : Nat) := ∃ b ∈ formas, 2^(54+ancho b) ∣ x+b

theorem incluida {x : Nat} (h : Corta x) : Ventana x := by
  obtain ⟨b,t,i,hb,ht,_,hi,he⟩ := h
  exact ⟨b,t,i,hb,ht,hi,he⟩

theorem apoyo (h : ∀ x, x%27=20 → Corta x → Banda.Acierto x) : Cuatro := by
  apply franja.mp
  intro b hb t ht hn
  obtain ⟨_,hr,hp⟩ := inicio hb ht
  apply Retiro.par_tres (y:=Nucleo b t) (by omega) hp
  exact fun i hi => h _ (conserva hr i) ⟨b,t,i,hb,ht,hn,hi,rfl⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem distintos : ∀ b ∈ formas, ∀ a ∈ formas, b≠a → Separa b a := by decide +kernel

theorem sin_exceso {x : Nat} (h : Corta x) : ¬Exceso x := by
  obtain ⟨b,t,i,hb,ht,hn,hi,rfl⟩ := h
  rintro ⟨a,ha,he⟩
  have h0 : ∀ u ∈ formas, 0<u := by decide
  have hb' := h0 b hb
  have ha' := h0 a ha
  have hs : 2^54 ∣ destino (Nucleo b t) i+a :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_add_right _ _)) he
  have hy := (inicio hb ht).1
  by_cases heq : b=a
  · subst a
    have hd : 2^53 ∣ Nucleo b t+b :=
      Nat.dvd_trans (by decide : 2^53 ∣ 2^54) ⟨_,hy⟩
    have hz := sin_retorno hb' hd hi (Nat.dvd_trans (by decide : 2^53 ∣ 2^54) hs)
    rw [hz,Dirigir.destino_cero,hy,Nat.pow_add] at he
    apply hn
    exact Transporte.cancelar_impar _ _ _ (by decide : 27%2=1)
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) he)
  apply lejos hb' (distintos b hb a ha heq) hi
  have hg := escala (Nucleo b t) i
  have hm := congrArg (9^i * ·) (show 4*Nucleo b t+1+(4*b-1)=4*(Nucleo b t+b) by omega)
  rw [Nat.mul_add,←hg,Nat.mul_left_comm _ 4,hy,Nat.mul_left_comm _ (2^54)] at hm
  clear hy he
  omega

theorem recuperar {x : Nat} (h : Cuatro) (hx : x%27=20) (he : Exceso x) :
    Primero x := by
  obtain ⟨b,hb,hd⟩ := he
  have hp : ∀ b ∈ formas, b%27=7 := by decide
  have hu := hp b hb
  have hm : 27 ∣ x+b := by clear hd; omega
  have h2 : 2^54 ∣ x+b := Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_add_right _ _)) hd
  obtain ⟨m,hh⟩ := hm
  rw [hh] at h2
  obtain ⟨t,ht⟩ := Transporte.cancelar_impar _ _ _ (by decide : 27%2=1) h2
  rw [ht,Nat.mul_left_comm] at hh
  have hn : 0<t := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,Nat.mul_zero] at hh
    omega)
  have ha := h b hb t hn
  rwa [←hh,Nat.add_sub_cancel] at ha

theorem general : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%27=20 → (Corta x ∨ (¬Exceso x ∧ ¬Cubre x)) → Banda.Acierto x := by
  constructor
  · intro h x hx _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  have hg := apoyo (fun x hx hv => h x hx (Or.inl hv))
  apply Veinte.criterio.mpr
  intro k
  by_cases hc : Cubre (P k)
  · exact acierto hg hc
  by_cases he : Exceso (P k)
  · exact ⟨1,by decide,by decide,recuperar hg (by unfold P; omega) he⟩
  exact h _ (by unfold P; omega) (Or.inr ⟨he,hc⟩)

theorem veintidos : (∀ n, 0<n → Llega n) ↔
    ∀ x, x%27=20 → ¬Profunda x → ¬Exceso x → Banda.Acierto x := by
  constructor
  · intro h x hx _ _
    exact SieteRelojes.equivalencia.mp h x (by omega)
  intro h
  apply general.mpr
  intro x hx hu
  apply h x hx
  · rintro ⟨b,hb,he⟩
    rcases hu with hv|hc
    · exact disjunta (incluida hv) hb (Nat.dvd_trans (by decide : 2^54 ∣ 2^68) he)
    obtain ⟨hp,hl,ha,hg⟩ := tabla68 b hb
    exact hc.2 ⟨b,68,1,hp,hl,by decide,by decide,he,ha,hg⟩
  rcases hu with hv|hc
  · exact sin_exceso hv
  exact hc.1

#print axioms apoyo
#print axioms sin_exceso
#print axioms general
#print axioms veintidos
end PuentesP
