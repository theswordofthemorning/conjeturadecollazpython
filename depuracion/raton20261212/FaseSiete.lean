/- Reloj lineal en la fase −7, también tras fijar bits adicionales. -/
import PrefijoOnce
namespace Dirigir
open Salidas Copa TresUnos SieteRelojes Fuego

def margen (A : Nat) := max (A/33) (3-A/33)
def limite (A h : Nat) := 16*margen A+22*h+52

def EnClase (x A h C L : Nat) := ∃ l w, l≤L ∧ w<2^l ∧ ∀ v,
  let y := x+2^(A+h)*(C*(w+2^l*v))
  iterar (A+h+l) y=iterar (A+h+l) (destino y 1)

theorem volver (A : Nat) :
    ∃ u v s p, u≤136 ∧ v≤136 ∧ s≤p+2+margen A ∧ p+2≤s+margen A ∧
    Datos A 7 u s ∧ Datos A 61 v p := by
  have tabla : ∀ r : Fin 33,
      (huella r.val 7).1≤136 ∧ (huella r.val 61).1≤136 ∧
      (huella r.val 7).2≤(huella r.val 61).2+2 ∧
      (huella r.val 61).2+2≤(huella r.val 7).2+3 := by decide +kernel
  let r : Fin 33 := ⟨A%33,by omega⟩
  obtain ⟨hu,hv,hs,hp⟩ := tabla r
  have cero (z : Nat) : Datos 0 z z 0 := datos rfl
  have a := componer
    (Fuego.repetir (cero 7) (datos (show huella 33 7=(7,22) by decide)) (A/33))
    (datos (e:=r.val) (h:=7) (b:=(huella r.val 7).1) (s:=(huella r.val 7).2) rfl)
  have b := componer
    (Fuego.repetir (cero 61) (datos (show huella 33 61=(61,21) by decide)) (A/33))
    (datos (e:=r.val) (h:=61) (b:=(huella r.val 61).1) (s:=(huella r.val 61).2) rfl)
  have he : 0+33*(A/33)+r.val=A := by unfold r; simp; omega
  rw [he] at a b
  exact ⟨_,_,_,_,hu,hv,by unfold margen; omega,by unfold margen; omega,a,b⟩

theorem poner_origen {A x t u s : Nat} (hn : x+7=2^A*t)
    (hd : Datos A 7 u s) (w : Nat) :
    iterar A (x+2^A*w)=iterar A x+3^s*w := by
  have h1 := hd _ _ hn
  have h2 := hd (x+2^A*w) (t+w) (by rw [Nat.mul_add]; omega)
  rw [Nat.mul_add] at h2
  omega

theorem poner_visita {A x t v p : Nat} (hn : x+7=2^A*t)
    (hd : Datos A 61 v p) (w : Nat) :
    iterar A (destino (x+2^A*w) 1)=iterar A (destino x 1)+3^(p+2)*w := by
  have h1 := visitante (d:=1) hd (by decide) (by decide) hn
  have h2 := visitante (d:=1) hd (by decide) (by decide)
    (show x+2^A*w+7=2^A*(t+w) by rw [Nat.mul_add]; omega)
  rw [Nat.mul_add] at h2
  simp only [Nat.mul_one] at h1 h2
  omega

theorem siete {x A t C : Nat} (hx : x+7=2^A*t) (hc : C%2=1) (h : Nat) :
    EnClase x A h C (limite A h) := by
  obtain ⟨u,v,s,p,hu,hv,hs,hp,ha,hb⟩ := volver A
  have ho := ha _ _ hx
  have ht := visitante (d:=1) hb (by decide) (by decide) hx
  change iterar A (destino x 1)+v=3^(p+2)*t at ht
  obtain ⟨l,w,hl,hw,he⟩ := prolongar ho hu ht hv hc hs hp h
  refine ⟨l,w,hl,hw,fun z => ?_⟩
  dsimp only
  rw [Nat.add_assoc A h, Nat.pow_add, Nat.mul_assoc (2^A) (2^h),
      sumar, sumar A (h+l) (destino _ _), poner_origen hx ha, poner_visita hx hb,
      Nat.mul_left_comm (3^s) (2^h), Nat.mul_left_comm (3^(p+2)) (2^h),
      ←Nat.mul_assoc (3^s) C, ←Nat.mul_assoc (3^(p+2)) C]
  exact he z

theorem familia (k A t : Nat) (hx : 15*k+11+7=2^A*t) (h : Nat) :
    ∃ l w, l≤limite A h ∧ w<2^l ∧ ∀ z,
      let y := 15*(k+2^(A+h)*(w+2^l*z))+11
      iterar (A+h+l) y=iterar (A+h+l) (9*y+2) := by
  obtain ⟨l,w,hl,hw,he⟩ := siete hx (C:=15) (by decide) h
  refine ⟨l,w,hl,hw,fun z => ?_⟩
  have ht := he z
  dsimp only at *
  rw [Nat.mul_left_comm (2^(A+h)) 15, show ∀ y, destino y 1=9*y+2 by
    intro y; have := escala y 1; omega] at ht
  rw [Nat.mul_add 15 k]
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

#print axioms volver
#print axioms siete
#print axioms familia

theorem reloj (k A t : Nat) (hx : 15*k+11+7=2^A*t) (ha : 132≤A) (ht : t%2=1) :
    ∃ l w, l≤16*(A/33)+74 ∧ w<2^l ∧ 2*(A+1+l)≤3*A+150 ∧ ∀ z,
      let y := 15*(k+2^(A+1)*(w+2^l*z))+11
      (∃ t', y+7=2^A*t' ∧ t'%2=1) ∧ iterar (A+1+l) y=iterar (A+1+l) (9*y+2) := by
  obtain ⟨l,w,hl,hw,he⟩ := familia k A t hx 1
  unfold limite margen at hl
  refine ⟨l,w,by omega,hw,by omega,fun z => ⟨?_,he z⟩⟩
  refine ⟨t+30*(w+2^l*z),?_,by omega⟩
  rw [Nat.mul_add 15 k,Nat.pow_succ,Nat.mul_assoc, Nat.mul_add (2^A) t,
      Nat.mul_left_comm 15 (2^A),←Nat.mul_assoc 15 2,show 15*2=30 by decide]
  omega

#print axioms reloj
end Dirigir
