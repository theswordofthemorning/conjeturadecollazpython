/- Tritonas. A la fecha ⌊log₂ x⌋ ambos relojes pueden aún mostrar
   su primera llegada a 1. Así se permiten adelantos y empates sin
   exigir que los sitios de encuentro estén por encima de dos. -/
import Empates
namespace TresMarcas.Ultimo
open IgualdadIdentitaria Salidas Intercambios QuinceMenos Orden

def Mejora (h x : Nat) :=
  ∃ z j, 0<z ∧ 3 ∣ z+1 ∧ (j<h ∨ (j=h ∧ z<x)) ∧ Coincide h j x z

theorem piso {v t : Nat} (a : iterar t v=1) : v≤2^t := by
  induction t generalizing v with
  | zero => simp only [iterar] at a; omega
  | succ t ih =>
    rw [iterar] at a
    have e := ih a
    rw [Nat.pow_succ]
    unfold T at e
    split at e <;> omega

theorem fecha {x t h : Nat} (u : Tiempo t x) (l : 2^h≤x) : h≤t := by
  apply Nat.le_of_not_gt
  intro a
  have g := Nat.pow_lt_pow_right (by decide : 1<2) a
  rcases u with b|b <;> have := piso b <;> omega

theorem cambiaFecha {x z h j t : Nat} (c : Coincide h j x z)
    (u : Tiempo t x) (l : h≤t) : Tiempo (j+(t-h)) z := by
  unfold Tiempo at *
  rw [←Nat.add_sub_of_le l,sumar h,sumar h] at u
  rw [sumar j,sumar j]
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · rwa [a,b] at u
  rw [a,b] at u
  exact Or.symm u

theorem porLlegada (H : Nat → Nat) (l : ∀ x, S x → ∀ t, Tiempo t x → H x≤t) :
    Collatz ↔ ∀ x, S x → ¬Mejora (H x) x → Acuerdo x := by
  constructor
  · intro c x s _
    exact ⟨fun _ => c _ (by omega),fun _ => c _ s.1⟩
  intro g
  have resuelve : ∀ t x, 0<x → 3 ∣ x+1 → Tiempo t x → Acuerdo x := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x
      induction x using Nat.strongRecOn with
      | ind x menor =>
        intro hx dv u
        by_cases impar : x%2=1
        · let z := (3*x+1)/2
          have a : iterar 1 x=z := Salidas.paso _ (by unfold z; omega)
          have b : iterar 1 (3*x+2)=3*z+2 := Salidas.paso _ (by unfold z; omega)
          have c : Coincide 1 0 x z := Or.inl ⟨a,b⟩
          have ht : 1≤t := by
            apply fecha u
            omega
          have w := cambiaFecha c u ht
          exact conserva c (ih _ (by omega) z (by unfold z; omega) (by unfold z; omega) w)
        by_cases f : x%4=2
        · exact mismo_destino (Intercambios.fusion f)
        have s : S x := ⟨hx,by omega,dv⟩
        by_cases m : Mejora (H x) x
        · obtain ⟨z,j,hz,dz,a,c⟩ := m
          have ht := l x s t u
          have w := cambiaFecha c u ht
          apply conserva c
          rcases a with lt|⟨e,lt⟩
          · exact ih _ (by omega) z hz dz w
          rw [show j+(t-H x)=t by omega] at w
          exact menor z lt hz dz w
        exact g x s m
  apply suficiente 0
  intro x s _
  constructor
  · intro a
    obtain ⟨t,b⟩ := uno a
    exact Iff.mp (resuelve t x s.1 s.2.2 (Or.inl b)) a
  intro a
  obtain ⟨t,b⟩ := uno a
  exact Iff.mpr (resuelve t x s.1 s.2.2 (Or.inr b)) a

theorem porFecha (H : Nat → Nat) (l : ∀ x, S x → 2^(H x)≤x) :
    Collatz ↔ ∀ x, S x → ¬Mejora (H x) x → Acuerdo x :=
  porLlegada H (fun x s _ u => fecha u (l x s))

theorem logaritmo :
    Collatz ↔ ∀ x, S x → ¬Mejora x.log2 x → Acuerdo x :=
  porFecha Nat.log2 (fun _ s => Nat.log2_self_le (Nat.ne_of_gt s.1))

theorem prolongar {h x : Nat} (m : Mejora h x) (k : Nat) : Mejora (h+k) x := by
  obtain ⟨z,j,hz,dz,r,c⟩ := m
  refine ⟨z,j+k,hz,dz,by omega,?_⟩
  unfold Coincide
  rw [sumar h,sumar h,sumar j,sumar j]
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨congrArg _ a,congrArg _ b⟩
  exact Or.inr ⟨congrArg _ a,congrArg _ b⟩

theorem obligaBloque {h x : Nat} (hh : 2≤h) (u : ¬Mejora h x) : Bloque h x := by
  apply primeraBloque hh
  rintro ⟨z,lt,b,a,_,d,_⟩
  exact u ⟨z,h,b.1,b.2.2,Or.inr ⟨rfl,lt⟩,Or.inl ⟨a,d⟩⟩

def corte : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x =>
    let c := corte k x
    if iterar c x=1 ∨ iterar c (3*x+2)=1 then c else c+1

theorem acotado {k x : Nat} : corte k x ≤ k ∧ (corte k x=k ∨ Tiempo (corte k x) x) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Or.inl rfl⟩
  | succ k ih =>
    rw [corte]
    split
    · rename_i e
      exact ⟨by omega,Or.inr e⟩
    rename_i e
    rcases ih.2 with a|a
    · exact ⟨by omega,Or.inl (by omega)⟩
    exact (e a).elim

theorem antes {x t : Nat} (k : Nat) (u : Tiempo t x) : corte k x ≤ t := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [corte]
    split
    · exact ih
    rename_i e
    have g : corte k x ≠ t := by
      intro f
      rw [←f] at u
      exact e u
    omega

theorem limitado (K : Nat → Nat) :
    Collatz ↔ ∀ x, S x → ¬Mejora (corte (K x) x) x → Acuerdo x :=
  porLlegada (fun x => corte (K x) x) (fun _ _ _ u => antes _ u)

theorem reserva {k x : Nat} (s : S x) (hk : x.log2≤k)
    (u : ¬Mejora (corte k x) x) : Bloque x.log2 x := by
  have hx : x≠0 := Nat.ne_of_gt s.1
  have g : x.log2≤corte k x := by
    rcases (acotado (k:=k) (x:=x)).2 with a|a
    · omega
    exact fecha a (Nat.log2_self_le hx)
  have hh : 2≤x.log2 := (Nat.le_log2 hx).mpr (by
    obtain ⟨_,_,_⟩ := s
    omega)
  apply obligaBloque hh
  intro m
  apply u
  have a := prolongar m (corte k x-x.log2)
  rwa [Nat.add_sub_of_le g] at a

theorem familia (t : Nat) : Mejora 8 (416+6912*t) := by
  have a := afin (k:=8) (r:=416) (x:=5) (s:=1) (by decide +kernel) 27 t
  have b := afin (k:=8) (r:=1250) (x:=44) (s:=2) (by decide +kernel) 81 t
  have c := afin (k:=8) (r:=44) (x:=5) (s:=3) (by decide +kernel) 3 t
  have d := afin (k:=8) (r:=134) (x:=44) (s:=4) (by decide +kernel) 9 t
  change iterar 8 (416+6912*t)=5+81*t at a
  change iterar 8 (1250+20736*t)=44+729*t at b
  change iterar 8 (44+768*t)=5+81*t at c
  change iterar 8 (134+2304*t)=44+729*t at d
  rw [show 1250+20736*t=3*(416+6912*t)+2 by omega] at b
  rw [show 134+2304*t=3*(44+768*t)+2 by omega] at d
  exact ⟨44+768*t,8,by omega,by omega,Or.inr ⟨rfl,by omega⟩,
    Or.inl ⟨a.trans c.symm,b.trans d.symm⟩⟩

#print axioms porLlegada
#print axioms limitado
#print axioms reserva
#print axioms familia
#print axioms piso
#print axioms cambiaFecha
#print axioms logaritmo
#print axioms prolongar
#print axioms obligaBloque
end TresMarcas.Ultimo
