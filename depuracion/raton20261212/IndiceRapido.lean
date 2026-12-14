/- El parámetro t se prescribe al principio y sólo se mueve la profundidad. -/
import IndiceFijo
namespace FijoP
open SeparacionP PruebaM Salidas TresUnos SieteRelojes

def punto (r t : Nat) := Y (12+2^(815+2*r)*t)
def tiempo (r : Nat) := 872+2*r

theorem punto_y (r t : Nat) :
    punto r t=Y 12+2^(tiempo r)*(27*9^12*Q (815+2*r) t) := by
  unfold punto tiempo
  rw [traslado_y (expansion _ _),show 815+2*r+57=872+2*r by omega]

theorem traducir {d : Nat} (hd : 1≤d) (hu : d≤7) (r t k : Nat) :
    (iterar (tiempo r+k) (punto r t)=iterar (tiempo r+k) (destino (punto r t) d) ∧
    peso (tiempo r+k) (punto r t)=peso (tiempo r+k) (destino (punto r t) d)+2*d) ↔
    Alineado k 2 1 0 (grupo d) (z r t) := by
  obtain ⟨ha,hp,h⟩ := vuelta r
  obtain ⟨hb,hq⟩ := h ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hb hq
  have hv := dividir (Y 12) d (tiempo r) k (27*9^12*Q (815+2*r) t)
  dsimp only at hv
  rw [punto_y,hv]
  unfold tiempo
  rw [ha,hb,hp,hq]
  have he : 3^(426+r)*(27*9^12*Q (815+2*r) t)=z r t := by
    rw [←Nat.mul_assoc,show 27*9^12=3^27 by decide,←Nat.pow_add,
      show 426+r+27=453+r by omega]
    rfl
  simp only [Alineado]
  rw [Nat.pow_add 3 (426+r) (grupo d),Nat.mul_comm (3^(426+r)) (3^(grupo d)),
    Nat.mul_assoc (3^(grupo d)),he,Nat.pow_zero,Nat.one_mul]
  exact and_congr_right fun _ => by omega

theorem rapido {w : Nat} (hw : w=458195247513 ∨ w=836353260175) :
    Alineado 40 2 1 0 20 w := by
  rcases hw with rfl|rfl <;> unfold Alineado <;> decide +kernel

def Cita (r t : Nat) :=
  iterar (tiempo r+40) (punto r t)=iterar (tiempo r+40) (destino (punto r t) 1) ∧
  ∀ i j, i≤tiempo r+39 → j≤tiempo r+39 →
    iterar i (punto r t)≠iterar j (destino (punto r t) 1)

theorem optimo {r t : Nat} (ht : t%2=1)
    (hz : z r t%2^40=458195247513 ∨ z r t%2^40=836353260175) : Cita r t := by
  have hh := levantar (rapido hz) (z r t/2^40)
  rw [Nat.mod_add_div] at hh
  have hl := (SeparacionP.uno (by omega : 815≤815+2*r)).1 t (by omega) 1 (by decide) (by decide)
  rw [show 815+2*r+57=tiempo r by unfold tiempo; omega,
    show tiempo r%2=0 by unfold tiempo; omega] at hl
  exact ⟨((traducir (by decide : 1≤1) (by decide) r t 40).mpr hh).1,hl⟩

theorem pronto {t : Nat} (ht : t%2=1) :
    ∃ r, r<2^38 ∧ ∀ j, Cita (r+2^38*j) t := by
  obtain ⟨a,ha,he⟩ : ∃ a, a≤1 ∧ (z a t%8=1 ∨ z a t%8=7) := by
    rcases alternativa ht 0 with h|h
    · exact ⟨0,by decide,h⟩
    exact ⟨1,by decide,h⟩
  obtain ⟨w,hw,hz,hl⟩ : ∃ w, w<2^(37+3) ∧ z a t%8=w%8 ∧
      (w=458195247513 ∨ w=836353260175) := by
    rcases he with h|h
    · exact ⟨458195247513,by decide,h,Or.inl rfl⟩
    exact ⟨836353260175,by decide,h,Or.inr rfl⟩
  obtain ⟨i,hi,h⟩ := clase (k:=37) (r:=a) (by omega) ht hw hz
  refine ⟨a+2*i,by omega,fun j => optimo ht ?_⟩
  rw [show a+2*i+2^38*j=a+2*(i+2^37*j) by omega,h j]
  exact hl

#print axioms traducir
#print axioms pronto
end FijoP
