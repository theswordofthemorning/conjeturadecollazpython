import Deriva

/-! Descartar dos ramas alineadas por separación de intervalos.
Una hoja aprobada marca todos los índices de su progresión. -/
namespace Deriva
open Salidas Reinicios FechaImpar CuatroImpares
set_option maxHeartbeats 15000000

abbrev Hoja := Nat → Nat → Nat → Bool
abbrev Ensayo := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def hijo (F : Ensayo) (b i r p v x u z a : Nat) : Bool :=
  let x' := alza b v x a
  let z' := alza b u z a
  F (i+1) (r+p*a) (p*2) (v+x'%2) (T x') (u+z'%2) (T z')

def posible (H : Nat) (f : Nat → Nat) (i v x u z : Nat) : Prop :=
  100*2^i≤101*3^v ∧ 100*2^i≤101*3^u ∧ i+u≤H+v ∧ i+v≤H+u ∧
  sitio H i v x≤sitio H i u z+f u ∧ sitio H i u z≤sitio H i v x+f v

instance (H : Nat) (f : Nat → Nat) (i v x u z : Nat) :
    Decidable (posible H f i v x u z) := by unfold posible; infer_instance

def revisar (H b : Nat) (f : Nat → Nat) (P : Hoja) : Nat → Ensayo
  | 0,_,_,_,_,_,_,_ => true
  | d+1,i,r,p,v,x,u,z =>
    if v=u ∧ x=z then P i r p
    else if posible H f i v x u z then
      hijo (revisar H b f P d) b i r p v x u z 0 &&
      hijo (revisar H b f P d) b i r p v x u z 1
    else true

def Marcado (P : Hoja) (h t : Nat) :=
  ∃ i r p k, i≤h ∧ t=r+p*k ∧ P i r p=true

variable {H i b v u x z j w y k r p : Nat} {f : Nat → Nat} {P : Hoja}

theorem cruce (ok : valida H f=true) (lim : i+j≤H)
    (a : Tramo i v (alza b v x k) j y w) (c : Tramo i u (alza b u z k) j y w) :
    posible H f i v x u z := by
  have hv := a.bajo
  have hu := c.bajo
  have m := intervalo ok lim a
  have n := intervalo ok lim c
  rw [traslada (by omega : v≤H)] at m
  rw [traslada (by omega : u≤H)] at n
  have e := a.impares
  have d := c.impares
  have x0 := cota_peso j (alza b v x k)
  have z0 := cota_peso j (alza b u z k)
  exact ⟨inicio a,inicio c,by omega,by omega,by omega,by omega⟩

theorem concede (d : Nat) (ok : valida H f=true) (lim : i+j≤H) (l : j<d)
    (ver : revisar H b f P d i r p v x u z=true)
    (a : Tramo i v (alza b v x k) j y w) (c : Tramo i u (alza b u z k) j y w) :
    Marcado P (i+j) (r+p*k) := by
  induction d generalizing i r p v u x z j k with
  | zero => omega
  | succ d ih =>
    rw [revisar] at ver
    by_cases eq : v=u ∧ x=z
    · rw [if_pos eq] at ver
      exact ⟨i,r,p,k,by omega,rfl,ver⟩
    rw [if_neg eq,if_pos (cruce ok lim a c), Bool.and_eq_true] at ver
    cases j with
    | zero =>
      have av : v=w := by simpa [peso] using a.impares
      have cu : u=w := by simpa [peso] using c.impares
      have ax : alza b v x k=y := a.llega
      have cz : alza b u z k=y := c.llega
      unfold alza at ax cz
      rw [av] at ax
      rw [cu] at cz
      omega
    | succ j =>
      let t := k%2
      let q := k/2
      have div : k=t+2*q := (Nat.mod_add_div k 2).symm
      have test : hijo (revisar H b f P d) b i r p v x u z t=true := by
        rcases Nat.mod_two_eq_zero_or_one k with e|e
        · unfold t
          rw [e]
          exact ver.1
        unfold t
        rw [e]
        exact ver.2
      rw [div] at a c
      have s := ih (i:=i+1) (r:=r+p*t) (p:=p*2) (j:=j) (k:=q)
        (by omega) (by omega) test (proximo a) (proximo c)
      rw [show i+(j+1)=i+1+j by omega,div,Nat.mul_add,← Nat.mul_assoc p 2,
        ← Nat.add_assoc]
      exact s

end Deriva
#print axioms Deriva.concede
