/- Retirar obligaciones del criterio sin acotar los relojes de encuentro. -/
import SieteEnClase
import CadenaOnce
namespace Retiro
open Salidas Copa TresUnos SieteRelojes SaltoTrece Banda Transporte Dirigir

theorem familia {x : Nat} (hx : x%15=11) (j : Nat) : destino x j%15=11 := by
  induction j with
  | zero => rwa [destino_cero]
  | succ j ih => rw [siguiente]; omega

theorem primero {y : Nat} (hy : y%15=11)
    (h : ∀ i, i<2^74 → Acierto (destino y i)) : Junta y (destino y 1) := by
  obtain ⟨i,hi,hb⟩ := bloque_cercano (4*y+1) (by omega)
  have hl := hasta_bloque (w:=4*y+1) (by omega) (by
    intro k hk
    rw [← escala, show (4*destino y k+1)/4=destino y k by omega]
    exact h k (by omega)) hb
  have hj := hl 1 (by decide)
  rw [← escala, Nat.add_sub_cancel, Nat.add_sub_cancel] at hj
  exact trans (vuelta (cuatro y)) (trans hj (cuatro _))

theorem par_tres {y : Nat} (hy : y%3=2) (hp : y%2=0)
    (h : ∀ i, i<2^48 → Acierto (destino y i)) : Junta y (destino y 1) := by
  obtain ⟨i,t,hi,ht⟩ := acotado (w:=4*y+1) (r:=1161934272546705) (k:=48)
      (by omega) (by omega) (by decide)
  have hb : BloquesTrece.Bloque (9^i*(4*y+1)) 7 :=
    ht.symm ▸ BloquesTrece.clase (by decide) BloquesTrece.par t
  have hl := hasta_bloque (w:=4*y+1) (by omega) (by
    intro k hk
    rw [← escala, show (4*destino y k+1)/4=destino y k by omega]
    exact h k (by omega)) hb
  have hj := hl 1 (by decide)
  rw [← escala, Nat.add_sub_cancel, Nat.add_sub_cancel] at hj
  exact trans (vuelta (cuatro y)) (trans hj (cuatro _))

theorem par {y : Nat} (hy : y%15=11) (hp : y%2=0)
    (h : ∀ i, i<2^48 → Acierto (destino y i)) : Junta y (destino y 1) :=
  par_tres (by omega) hp h

theorem paridad (y i : Nat) : destino y i%2=y%2 := by
  induction i with
  | zero => rw [destino_cero]
  | succ i ih => rw [siguiente]; omega

/- Una coincidencia entre salidas de dos prefijos negativos. -/
def Coincide (h d e b j f m : Nat) :=
  let u := Fuego.huella e ((9^d*(4*h-1)+1)/4)
  let v := Fuego.huella f ((9^j*(4*b-1)+1)/4)
  0<h ∧ 0<b ∧ 4*((9^d*(4*h-1)+1)/4)=9^d*(4*h-1)+1 ∧
  4*((9^j*(4*b-1)+1)/4)=9^j*(4*b-1)+1 ∧
  u.1=v.1 ∧ u.2+2*d=v.2+2*j+m

instance (h d e b j f m : Nat) : Decidable (Coincide h d e b j f m) := by
  unfold Coincide
  infer_instance

theorem enlazar {x y t h d e b j f m : Nat} (hc : Coincide h d e b j f m)
    (hx : x+h=2^e*t) (hy : y+b=2^f*(3^m*t)) :
    iterar e (destino x d)=iterar f (destino y j) := by
  obtain ⟨hh,hb,hu,hv,ha,hs⟩ := hc
  have h1 := Fuego.visitante (d:=d) (Fuego.datos (e:=e) (h:=((9^d*(4*h-1)+1)/4))
    (Prod.eta _).symm) hu hh hx
  have h2 := Fuego.visitante (d:=j) (Fuego.datos (e:=f) (h:=((9^j*(4*b-1)+1)/4))
    (Prod.eta _).symm) hv hb hy
  rw [ha,hs,Nat.pow_add _ _ m,Nat.mul_assoc] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

def Cruce (h d e b f m j : Nat) :=
  1≤d ∧ d≤7 ∧ j≤1 ∧ Coincide h 0 e b j f m ∧ Coincide h d e b (1-j) f m

instance (h d e b f m j : Nat) : Decidable (Cruce h d e b f m j) := by
  unfold Cruce
  infer_instance

theorem transferir {x y t h d e b f m j : Nat} (hc : Cruce h d e b f m j)
    (hx : x+h=2^e*t) (hy : y+b=2^f*(3^m*t)) :
    Junta x (destino x d) ↔ Junta y (destino y 1) := by
  obtain ⟨_,_,hj,h1,h2⟩ := hc
  have ha := enlazar h1 hx hy
  have hb := enlazar h2 hx hy
  rw [destino_cero] at ha
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [destino_cero] at ha
    exact Transporte.equiv (H:=e+f) (Or.inl
      ⟨⟨e,f,by omega,by omega,ha⟩,⟨e,f,by omega,by omega,hb⟩⟩)
  · rw [show 1-1=0 by decide,destino_cero] at hb
    exact Transporte.equiv (H:=e+f) (Or.inr
      ⟨⟨e,f,by omega,by omega,ha⟩,⟨e,f,by omega,by omega,hb⟩⟩)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem siete : Cruce 7 2 18 280 16 5 0 := by decide
theorem uno : Cruce 1 1 15 472 25 0 0 := by decide
theorem cinco : Cruce 5 1 22 118 23 3 1 := by decide

#print axioms transferir
#print axioms siete
#print axioms uno
#print axioms cinco

theorem aplicar {x t h d e b f m j : Nat} (hc : Cruce h d e b f m j)
    (hx : x+h=2^e*t) (ht : let y := 2^f*(3^m*t)-b
      y+b=2^f*(3^m*t) ∧ x<y ∧ y%15=11 ∧ y%2=0)
    (hr : ∀ y, y%15=11 → y%2=0 → 2^f ∣ y+b → y+b=2^f*(3^m*t) → Junta y (destino y 1)) :
    Acierto x := by
  obtain ⟨hy,_,ha,hb⟩ := ht
  exact ⟨d,hc.1,hc.2.1,(transferir hc hx hy).mpr
    (hr _ ha hb ⟨3^m*t,hy⟩ hy)⟩

#print axioms par
#print axioms aplicar

def Admisible (h e b f m : Nat) :=
  2^e+b<2^f*3^m ∧ 2 ∣ b ∧ 0<f ∧
  ∀ r : Fin 15, 2^e*r.val%15=(11+h)%15 →
    2^f*3^m*r.val%15=(11+b)%15

instance (h e b f m : Nat) : Decidable (Admisible h e b f m) := by
  unfold Admisible
  infer_instance

theorem verificar {x t h e b f m : Nat} (hc : Admisible h e b f m)
    (hx : x%15=11) (ht : x+h=2^e*t) :
    let y := 2^f*(3^m*t)-b
    y+b=2^f*(3^m*t) ∧ x<y ∧ y%15=11 ∧ y%2=0 := by
  obtain ⟨hc,hb,hf,hr⟩ := hc
  have hn : 0<t := Nat.pos_of_ne_zero (by intro he; rw [he,Nat.mul_zero] at ht; omega)
  have hg := Nat.mul_lt_mul_of_pos_right hc hn
  rw [Nat.add_mul,← ht,Nat.mul_assoc (2^f)] at hg
  have hl : b≤b*t := Nat.le_mul_of_pos_right _ hn
  have hi := hr ⟨t%15,by omega⟩ (by
    change 2^e*(t%15)%15=(11+h)%15
    rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←ht]; omega)
  change 2^f*3^m*(t%15)%15=(11+b)%15 at hi
  rw [Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,Nat.mul_assoc (2^f)] at hi
  have hp : 2 ∣ 2^f*(3^m*t) :=
    Nat.dvd_trans (show 2 ∣ 2^f from Nat.pow_dvd_pow 2 (show 1≤f by omega)) (Nat.dvd_mul_right _ _)
  dsimp
  omega

#print axioms verificar
end Retiro
