/- Desde cualquier corte H, con B pares anteriores, una racha larga
   reduce la visita a un conjunto finito de niveles en los dos lados. -/
import CosteSalidaUniversal
import MesetaUniversal
import RigidezDemora
namespace RamaImpar.Universal
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
attribute [local irreducible] iterar peso T

theorem errorCorto (i x : Nat) :
    2^i*(iterar i x+1)≤3^(peso i x)*(x+1)+3^(i-1) := by
  have c := cantidad i x
  have u := (errorPares i x).1
  by_cases e : peso i x=i
  · rw [e,Nat.sub_self,Nat.pow_zero] at u
    rw [e]
    exact Nat.le_trans u (Nat.le_add_right _ _)
  have b (d : Nat) : 2^(d+1)≤1+3^d := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.pow_succ 2 (d+1),Nat.pow_succ 3 d]
      have := Nat.pow_pos (n:=d) (by decide : 0<3)
      omega
  have z := b (i-peso i x-1)
  rw [show i-peso i x-1+1=i-peso i x by omega] at z
  have a := Nat.mul_le_mul_left (3^peso i x) (Nat.add_le_add_left z x)
  rw [←Nat.add_assoc,Nat.mul_add _ (x+1),←Nat.pow_add,
      show peso i x+(i-peso i x-1)=i-1 by omega] at a
  exact Nat.le_trans u a

theorem separa {H B p s h q x m J : Nat} (hp : 2≤p) (hb : H+2≤p+B)
    (hs : Umbral B (h-peso h x-1) s) (cx : x+1=3^s*q)
    (al : Alcanza (H+s+h) (p+s+peso h x) (iterar h x) m J) :
    ∃ j L, J=j+h ∧ L+peso h (iterar j m)=s+peso h x ∧
      s≤L+(h-peso h x) ∧ L≤s+B+1 ∧
      iterar j m+1=3^L*q ∧ Alcanza (H+s) (p+L) (3^L*q-1) m j := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (reloj hb hs al.2.2)
  rw [Nat.add_comm] at hj
  subst J
  let u := peso h x
  let v := peso h (iterar j m)
  let L := s+u-v
  let w := peso j m
  let e := j-w
  let z := 3^L*q
  have uv : u≤h := cantidad _ _
  have vh : v≤h := cantidad _ _
  have wu : w≤j := cantidad _ _
  have lv : L+v=s+u := by have := hs.1; unfold L u; omega
  obtain ⟨igual,pesos,c⟩ := al
  rw [Salidas.sumar] at igual
  rw [sumaPesos] at pesos c
  change w+v≤p+s+u at pesos
  have w1 : w≤p+L := by omega
  have recorte : 2^j*3^(p+L-w)≤9*2^(H+s) := by
    rw [show p+s+peso h x-(peso j m+peso h (iterar j m))=p+L-w by
          change p+s+u-(w+v)=p+L-w; omega,
        Nat.pow_add 2 j h,Nat.mul_comm (2^j), Nat.mul_assoc,
        Nat.pow_add 2 (H+s) h,Nat.mul_comm (2^(H+s)),←Nat.mul_assoc 9,
        Nat.mul_comm 9,Nat.mul_assoc (2^h) 9] at c
    exact Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos h)
  have he : e+L+p≤H+s+3 := by
    have g := Nat.pow_le_pow_left (by decide : 2≤3) (p+L-w)
    have t := Nat.le_trans (Nat.mul_le_mul_left _ g) recorte
    rw [←Nat.pow_add] at t
    apply Nat.le_of_not_gt
    intro no
    have k := Nat.pow_le_pow_right (n:=2) (by decide)
      (show H+s+4≤j+(p+L-w) by unfold e at no; omega)
    rw [Nat.pow_add 2 (H+s) 4] at k
    have := Nat.two_pow_pos (H+s)
    omega
  have vale : iterar j m+1=z := by
    apply Classical.byContradiction
    intro d
    have a1 := lejos (c:=min w L) (show min w L≤peso j m from Nat.min_le_left _ _)
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (Nat.min_le_right w L)) q) d
    have eq : 3^v*z=3^u*(x+1) := by
      unfold z
      rw [cx,←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add,
          show v+L=u+s by omega]
    let R := max u (h-1)
    have a2 : 3^v*dist (iterar j m+1) z≤3^R := by
      have a3 := errorCorto h x
      have a4 := errorCorto h (iterar j m)
      have a5 := (errorAumentado h x).1
      have a6 := (errorAumentado h (iterar j m)).1
      rw [igual] at a4 a6
      have g := Nat.pow_le_pow_right (n:=3) (by decide) (show h-1≤R by unfold R; omega)
      rw [←escalaDist,eq]
      unfold u v at *
      unfold dist
      omega
    have v1 : v≤R := by
      have m := Nat.le_trans (Nat.le_mul_of_pos_right (3^v)
        (show 0<dist (iterar j m+1) z by unfold dist; omega)) a2
      exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp m
    have U : Umbral B (R-u) s := by rw [show R-u=h-u-1 by unfold R; omega]; exact hs
    exact distancia hb hp U lv (by unfold R; omega : u≤R) v1 w1 he a1 a2
      (by rw [show e+w=j by unfold e; omega]; exact recorte)
  refine ⟨j,L,rfl,lv,?_,by omega,vale,?_,w1,recorte⟩
  · change s≤L+(h-u)
    omega
  · change iterar j m=z-1
    omega

def Nivel (n H s q x h L : Nat) : Prop :=
  let y := 3^L*q-1
  s≤L+(h-peso h x) ∧ L≤s+(H-peso H n)+1 ∧
  Listo n (H+s) (peso H n+2+L) y ∧
  iterar h y=iterar h x ∧ L+peso h y=s+peso h x

theorem criterio {n H s q x h : Nat} (p : 0<n) (r : iterar H n+1=2^s*q)
    (cx : x+1=3^s*q) (hs : Umbral (H-peso H n) (h-peso h x-1) s) :
    Directa n (H+s+h) ↔ ∃ L, Nivel n H s q x h L := by
  have e : iterar (H+s) n=x := by
    have f := unos r
    rw [←Salidas.sumar] at f
    omega
  have t : iterar (H+s+h) n=iterar h x := by rw [Salidas.sumar,e]
  have w : peso (H+s+h) n+2=peso H n+2+s+peso h x := by
    rw [sumaPesos,e,sumaPesos,pesoUnos (show 2^s∣_ from ⟨_,r⟩)]
    omega
  rw [directaListo p,w,t]
  constructor
  · rintro ⟨m,J,mp,ml,v⟩
    obtain ⟨j,L,rfl,l,a,b,_,g⟩ := separa (by omega) (by omega) hs cx v
    refine ⟨L,a,b,⟨m,j,mp,ml,g⟩,?_,?_⟩
    · rw [←g.1,←Salidas.sumar,v.1]
    · rwa [←g.1]
  · rintro ⟨L,_,_,g,y,l⟩
    have v := sigueListo g h
    rw [y,Nat.add_assoc (peso H n+2),l,←Nat.add_assoc] at v
    exact v

#print axioms errorCorto
#print axioms separa
#print axioms criterio
end RamaImpar.Universal
