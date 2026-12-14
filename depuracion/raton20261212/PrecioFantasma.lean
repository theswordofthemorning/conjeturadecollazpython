/- El producto de los cambios controla la longitud con un número acotado de tramos. -/
import CambiosFantasma

namespace CambiosFantasma
open CadenaDeCortes Salidas TresUnos
open PuenteFases (referencia)

structure Tramo where
  l : Nat
  g : Nat

def pasos : List Tramo → Nat
  | [] => 0
  | c::cs => c.l + pasos cs

def Imitacion : Nat → List Tramo → Prop
  | _, [] => True
  | x, c::cs => Sigue c.l x c.g ∧ Imitacion (iterar c.l x) cs

def cambios : Int → List Tramo → Nat
  | _, [] => 1
  | h, c::cs => max 1 ((c.g:Int)-h).natAbs * cambios (referencia c.l c.g) cs

theorem positivo {x : Nat} (hx : 0<x) (l : Nat) : 0<iterar l x := by
  induction l generalizing x with
  | zero => exact hx
  | succ l ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem recorrer {x : Nat} {cs : List Tramo} (hi : Imitacion x cs) (hx : 0<x)
    {xs : List Termino} {t : Nat} {h : Int}
    (hp : Parcial xs t (peso (pasos cs) x) x h) :
    ∃ ys, ys.length=xs.length+cs.length ∧ precio ys=precio xs*cambios h cs ∧
      Cadena ys (t+pasos cs) ∧ ∀ z ∈ ys, z.t≤t+pasos cs ∧ z.q≤t+pasos cs := by
  induction cs generalizing x xs t h with
  | nil =>
    refine ⟨xs,by simp,by simp [cambios],hp.1,?_⟩
    intro z hz
    simpa [pasos,peso] using hp.2.2 z hz
  | cons c cs ih =>
    obtain ⟨hs,hc⟩ := hi
    rw [pasos,InicioTernario.peso_suma] at hp
    have hu := unir hp hs hx
    obtain ⟨ys,hl,he,ha,hb⟩ := ih hc (positivo hx _) hu
    rw [pasos,← Nat.add_assoc]
    refine ⟨ys,?_,?_,ha,hb⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢
      omega
    · rw [he,cambios,← Nat.mul_assoc]
      simp [precio,factor]

theorem coste {R r K x : Nat} {cs : List Tramo}
    (he : Estimacion R r K) (hr : 4*R≤r)
    (hx : 0<x) (hi : Imitacion x cs) (hl : cs.length≤R) :
    2^((r-4*R)*pasos cs) ≤ K^R * (cambios (-(x:Int)) cs)^r := by
  obtain ⟨ys,hy,hp,hc,hz⟩ := recorrer hi hx (inicio x _)
  simp only [List.length_nil,Nat.zero_add] at hy hc hz
  have h := precio_total he hr hc (by omega) hz
  rw [hp] at h
  simpa [precio] using h

/-- La única sublista mínima con la misma suma pierde el primer sumando. -/
theorem cancelacion :
    Imitacion 2 [⟨1,10⟩,⟨1,61⟩,⟨1,82⟩] ∧
    List.map valor [⟨0,1,12⟩,⟨1,1,56⟩,⟨2,0,-9⟩]=[36,336,-36] ∧
    suma [⟨0,1,12⟩,⟨1,1,56⟩,⟨2,0,-9⟩]=suma [⟨1,1,56⟩] := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  simp [Imitacion,Sigue,iterar,T]

#print axioms cancelacion
#print axioms recorrer
#print axioms coste
end CambiosFantasma
