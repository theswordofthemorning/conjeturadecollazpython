/- Orígenes arbitrariamente grandes con bajada al final del guion. -/
import RealizarCamaleonas

namespace Camaleonas
open CambiosFantasma Salidas TresUnos

theorem bajada {j q e m : Nat} (hm : 2≤m) (hj : j=q+e)
    (he : e≤3*m+extra q) (hd : 3^q<2^j) (A : Nat) :
    ∃ x cs, A<x ∧ x%3≠0 ∧ Valida cs ∧ cs.length≤m ∧ pasos cs=j ∧
        peso j x=q ∧ Imitacion x cs ∧ iterar j x<x := by
  obtain ⟨cs,hv,hl,hq,hp⟩ := construir hm he
  rw [←hj] at hp
  obtain ⟨n,hn,hu⟩ := realizar cs
  rw [hp] at hu
  let b := A+3^j
  obtain ⟨t,ht⟩ := ajustar j (n+2^j*b)
  rw [Nat.add_assoc,←Nat.mul_add] at ht
  let x := n+2^j*(b+t)
  have hb : b<x := by
    have := Nat.mul_le_mul_right (b+t) (show 1≤2^j from Nat.pow_pos (by decide))
    unfold x
    omega
  have hx : 3^j<x ∧ A<x := by have : 0<3^j := Nat.pow_pos (by decide); unfold b at hb; omega
  have hi : Imitacion x cs := hu (b+t)
  have hw : peso j x=q := by rw [←hp,peso_total hi,hq]
  refine ⟨x,cs,hx.2,by unfold x; omega,hv,hl,hp,hw,hi,?_⟩
  have hc := (Dirigir.producto j x).2
  rw [hw] at hc
  have hd' := Nat.mul_le_mul_right x (show 3^q+1≤2^j from hd)
  rw [Nat.add_mul,Nat.one_mul] at hd'
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.mul_le_mul_left (2^j) h
  omega

set_option exponentiation.threshold 4000 in
theorem limite_entero (A : Nat) :
    ∃ x cs, A<x ∧ x%3≠0 ∧ Valida cs ∧ cs.length=11 ∧ pasos cs=3861 ∧
        peso 3861 x=2436 ∧ Imitacion x cs ∧ iterar 3861 x<x := by
  obtain ⟨x,cs,hx,ht,hv,hm,hp,hq,hi,hd⟩ :=
    bajada (q:=2436) (e:=1425) (m:=11) (j:=3861) (by decide) rfl (by decide)
      (by decide +kernel) A
  have hb := retorno (x:=x) (cs:=cs) (by omega) hv hi (by omega) (by rw [hp]; omega)
  exact ⟨x,cs,hx,ht,hv,by omega,hp,hq,hi,hd⟩

theorem salida_impar {cs : List Tramo} {x : Nat} (hv : Valida cs)
    (hi : Imitacion x cs) (hp : 0<pasos cs) (hx : x%2=1) :
    7*pasos cs+4 ≤ 11*peso (pasos cs) x + 21*cs.length := by
  cases cs with
  | nil => rw [pasos] at hp; omega
  | cons c cs =>
    obtain ⟨hc,hg⟩ := hv c (by simp)
    have hf : PuenteFases.F c.g ∈ fases :=
      (show ∀ g ∈ fases, PuenteFases.F g ∈ fases by decide +kernel) c.g hg
    have hb := por_tramo _ hf (c.l-1)
    unfold Cota at hb
    have ht := por_lista (cs:=cs) (fun a ha => hv a (by simp [ha]))
    rw [peso_total hi,cuenta,pasos,List.length_cons]
    have hl : c.l=c.l-1+1 := by omega
    have hs : Sigue c.l x c.g := hi.1
    rw [hl,Sigue] at hs
    rw [hl,PuenteFases.peso,←hs.1,hx]
    unfold extra at hb ht
    omega

#print axioms salida_impar
#print axioms bajada
#print axioms limite_entero
end Camaleonas
