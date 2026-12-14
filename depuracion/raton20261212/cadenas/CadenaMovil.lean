/- Cambiamos de referencia al discrepar. Los prefijos son no nulos
   mientras las dos fases no se hayan reunido. -/
import ErrorMovil
import PrecioDeCortes

namespace Camaleonas.Movil
open Salidas TresUnos CadenaDeCortes
variable {d n t x q B : ℕ} {E : ℤ} {xs : List Termino}

def Vigente (E : ℤ) (d x t q : ℕ) (xs : List Termino) :=
  Cadena xs t ∧ suma xs = (2:ℤ)^t*3^q*normal E d x ∧
  ∀ z ∈ xs, z.t≤t ∧ z.q≤t+q

theorem enlazar {ys : List Termino}
    (hs : suma ys=(2:ℤ)^t*3^q*normal E d x) (hn : normal E d x≠0) :
    Enlace ys t := by
  have hv := mul_ne_zero (mul_ne_zero (by positivity : (2:ℤ)^t≠0)
    (by positivity : (3:ℤ)^q≠0)) hn
  have hu : suma ys≠0 := hs.symm ▸ hv
  refine ⟨fun h => absurd (by simp [h,suma]) hu,fun _ => ⟨hu,?_⟩⟩
  rw [hs,mul_assoc]
  exact dvd_mul_right _ _

theorem empezar (q : ℕ) (hn : normal E d x≠0) :
    Vigente E d x 0 q [⟨0,q,normal E d x⟩] := by
  have hc : Cadena [] 0 := by
    refine ⟨⟨fun _ => rfl,by simp⟩,?_⟩
    intro as z bs he
    have := congrArg List.length he
    simp at this
  have hs : suma [⟨0,q,normal E d x⟩]=(2:ℤ)^0*3^q*normal E d x := by simp [suma,valor]
  exact ⟨anadir (z:=⟨0,q,normal E d x⟩) hc (enlazar hs hn),hs,by simp⟩

theorem avanzar (hv : Vigente E d x t (x%2+q) xs)
    (hn : normal E d (T x)≠0) (hb : (error E d x).natAbs≤B) (hp : 0<B) :
    ∃ ys, Vigente E d (T x) (t+1) q ys ∧
      ys.length=xs.length+(if x%2=iterar d x%2 then 0 else 1) ∧
      precio ys ≤ precio xs * B^(if x%2=iterar d x%2 then 0 else 1 : ℕ) := by
  have hh : suma xs+2^t*3^q*error E d x = (2:ℤ)^(t+1)*3^q*normal E d (T x) := by
    rw [hv.2.1,error,pow_succ,pow_add]
    ring
  split
  next h =>
    rw [sin_error E h,mul_zero,add_zero] at hh
    refine ⟨xs,⟨⟨enlazar hh hn,hv.1.2⟩,hh,?_⟩,by simp,by simp⟩
    intro z hz
    have := hv.2.2 z hz
    omega
  next h =>
    let z : Termino := ⟨t,q,error E d x⟩
    have hs : suma (xs++[z])=(2:ℤ)^(t+1)*3^q*normal E d (T x) := by
      rw [show suma (xs++[z]) = suma xs+valor z by simp [suma]]
      exact hh
    refine ⟨xs++[z],⟨anadir (z:=z) hv.1 (enlazar hs hn),hs,?_⟩,by simp,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h'|h'
      · have := hv.2.2 w h'
        omega
      · simp only [List.mem_singleton] at h'
        subst w
        simp only [z]
        omega
    · rw [show precio (xs++[z])=precio xs*factor z by simp [precio],pow_one]
      exact Nat.mul_le_mul_left _ (max_le hp hb)

theorem recorrer (he : E≠0) (hm : Multiplo d n x E)
    (hn : iterar n x≠iterar n (iterar d x)) (hb : 6*(E.natAbs*3^d) ≤ B) (hp : 0<B)
    (hv : Vigente E d x t (peso n x) xs) :
    ∃ ys, Cadena ys (t+n) ∧ (∀ z ∈ ys, z.t≤t+n ∧ z.q≤t+n) ∧
      ys.length=xs.length+distancia d n x ∧ precio ys≤precio xs*B^distancia d n x := by
  induction n generalizing t x xs with
  | zero => simpa [peso,distancia,desacuerdos,ventajas] using
      (show ∃ ys, Cadena ys t ∧ (∀ z ∈ ys, z.t≤t ∧ z.q≤t) ∧ ys.length=xs.length ∧
        precio ys≤precio xs from ⟨xs,hv.1,by simpa [peso] using hv.2.2,rfl,le_rfl⟩)
  | succ n ih =>
    have hu : Multiplo d n (T x) E := fun i hi => hm (i+1) (by omega)
    have hm' : divisor d x ∣ E := hm 0 (by omega)
    have hm'' : divisor d (T x) ∣ E := hu 0 (by omega)
    rw [iterar,iterar,←correr] at hn
    have hx : T x≠iterar d (T x) := fun h => hn (congrArg (iterar n) h)
    rw [peso,Nat.add_comm (peso n (T x))] at hv
    obtain ⟨ys,hy,hl,hp'⟩ := avanzar hv (normal_ne he hm'' hx)
      ((cota_error he hm' hm'').trans hb) hp
    obtain ⟨zs,hz,ht,hl',hp''⟩ := ih hu hn hy
    rw [show t+(n+1)=t+1+n by omega,inicio_distancia]
    refine ⟨zs,hz,ht,by rw [hl',hl,add_assoc],?_⟩
    rw [pow_add,←mul_assoc]
    exact hp''.trans (Nat.mul_le_mul_right _ hp')

#print axioms avanzar
#print axioms recorrer
end Camaleonas.Movil
