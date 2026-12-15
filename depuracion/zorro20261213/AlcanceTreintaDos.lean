/- La familia de la visita inferior en 32 queda fuera del criterio
   de los ocho niveles y del corte temprano en 19. -/
import FamiliaTreintaDos
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000
attribute [local irreducible] iterar peso T

theorem residuos32 : (List.range 64).all (fun i =>
    let r := 4092+32768*i
    iterar 21 r != iterar 21 (3*(r+1)-1))=true := by decide +kernel

theorem fueraOcho (t : Nat) : ¬Gana (familia32 t) := by
  have e : iterar 16 (familia32 t)=7714971641+11609505792*t := by
    have v := (alzar 16 2854174111 (65536*t)).1
    rw [show iterar 16 2854174111=7714971641 by decide +kernel,
        show peso 16 2854174111=11 by decide +kernel] at v
    unfold familia32
    rw [show 2^32*t=2^16*(65536*t) by omega,v]
    omega
  rintro ⟨k,d,q,r,u,m,j,a,_,o,l,_,_,x,_,v,w⟩
  have f : k+d<2 := by
    by_cases b : 2≤k+d
    · obtain ⟨z,h⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 b)
        (show 2^(k+d) ∣ iterar 16 (familia32 t)+1 from ⟨_,x⟩)
      omega
    omega
  have hk : k=1 := by omega
  have hd : d=0 := by omega
  subst d k
  rw [Nat.pow_zero,Nat.one_mul] at v
  have cb : r=4092+32768*(r/32768) := by omega
  have p := List.all_eq_true.mp residuos32 (r/32768) (List.mem_range.mpr (by omega))
  dsimp only at p
  rw [←cb,bne_iff_ne] at p
  exact p w.1

theorem exterior32 {t : Nat} (p : Admitido32 t) : Falla (familia32 t) 19 ∧ ¬Gana (familia32 t) :=
  ⟨prefijoVariable (pertenece32 p) (separada32 t).1 19 (by decide) (by decide),fueraOcho t⟩

theorem abunda32 (d L K : Nat) :
    ∃ t q, K<t ∧ t%9=d%9 ∧ iterar 32 (familia32 t)+1=2^(L+1)*q ∧ 3^(L+1)*q%4=1 := by
  let a := iterar 32 (familia32 d)+1
  let p := peso 32 (familia32 d)+2
  obtain ⟨b,x,u⟩ := ajustar (a+3^p*(K+1)) 0 (3^p) (L+1) (imparTres _)
  rw [Nat.zero_add] at u
  obtain ⟨c,y,v⟩ := ajustar (3^(L+1)*x) 1 (3^(L+1+p)) 2 (imparTres _)
  refine ⟨d+9*(K+1+b+2^(L+1)*c),x+3^p*c,by omega,by omega,?_,?_⟩
  · have eq (j : Nat) : familia32 (d+9*j)=familia32 d+9*2^32*j := by unfold familia32; omega
    rw [eq,(alzarNueve 32 _ _).1]
    change iterar 32 (familia32 d)+3^p*(K+1+b+2^(L+1)*c)+1=_
    rw [Nat.mul_add,Nat.mul_add _ (K+1),Nat.mul_add (2^(L+1)),
        Nat.mul_left_comm (3^p) (2^(L+1))]
    unfold a at u
    omega
  · rw [Nat.pow_add 3 _ p,Nat.mul_assoc] at v
    rw [Nat.mul_add,v]
    omega

#print axioms residuos32
#print axioms exterior32
#print axioms abunda32
end RamaImpar.Dos
