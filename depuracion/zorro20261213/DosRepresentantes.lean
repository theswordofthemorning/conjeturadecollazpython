/- Dos lados fijos para todos los horizontes comunes. -/
import SincroniaHuellas
namespace SincroniaHuellas
open Salidas TerminalesHuella RedHuellas OrdenHuellas RaicesGrafo
open ComponenteTerminal ParesRelativos
variable {L H z x y n i j k h t : Nat}

def Marca (n i j k : Nat) :=
  ∃ d u, TramoComun.Clase n d u ∧ j=i+(3*d+(if u=0 then 3 else 1)) ∧ k=i+(3*d+u+3)

theorem pareja {a b c d e f g l m : Nat}
    (p : Marca n a b c) (q : Marca n d e f) (r : Marca n g l m)
    (x : a≤d) (y : a≤g) (z : m≤f) : c≤m ∨ b≤e ∨ l≤e := by
  obtain ⟨u,i,h,rfl,rfl⟩ := p
  obtain ⟨v,j,h',rfl,rfl⟩ := q
  obtain ⟨w,k,h'',rfl,rfl⟩ := r
  unfold TramoComun.Clase at h h' h''
  rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with t|t|t
  · by_cases g : i=0
    · left; omega
    right; left
    split <;> split <;> omega
  · right; right
    rw [if_neg (show k≠0 by omega),if_neg (show j≠0 by omega)]
    omega
  right; right
  rw [if_pos (show k=0 by omega),if_pos (show j=0 by omega)]
  omega

theorem dos (a : Miembro L H z x) :
    ∃ b c, Miembro L H z b ∧ Miembro L H z c ∧
      ∀ y, Miembro L H z y → ∀ h t, Huella (Red L H z) y h t →
        Huella (Red L H z) b h t ∨ Huella (Red L H z) c h t := by
  by_cases u : ∃ y i t, Miembro L H z y ∧ Hoja (iterar i y) t ∧ ¬Red L H z t
  · obtain ⟨y,i,t,l,w,f⟩ := u
    obtain ⟨n,q⟩ := comun l w f
    let P := fun y i j k => Miembro L H z y ∧ Marca n i j k ∧ Perfil (Red L H z) y n i j k
    have e : ∀ y, Miembro L H z y → ∃ i j k, P y i j k := by
      intro r o
      obtain ⟨m,d,u,_,c,g,_⟩ := q r o
      exact ⟨_,_,_,o,⟨d,u,c,rfl,rfl⟩,g⟩
    obtain ⟨I,J,K,g⟩ := e x a
    obtain ⟨i1,_,⟨b,j1,k1,o1,m1,r1⟩,p1⟩ := minimo
      (P:=fun i => ∃ y j k, P y i j k) (l:=I) ⟨x,J,K,g⟩
    obtain ⟨j2,_,⟨c,i2,k2,o2,m2,r2⟩,p2⟩ := minimo
      (P:=fun j => ∃ y i k, P y i j k) (l:=J) ⟨x,I,K,g⟩
    obtain ⟨k3,_,⟨d,i3,j3,o3,m3,r3⟩,p3⟩ := minimo
      (P:=fun k => ∃ y i j, P y i j k) (l:=K) ⟨x,I,J,g⟩
    have h := pareja m1 m2 m3 (Nat.le_of_not_gt fun r => p1 i2 r ⟨c,j2,k2,o2,m2,r2⟩)
      (Nat.le_of_not_gt fun r => p1 i3 r ⟨d,j3,k3,o3,m3,r3⟩)
      (Nat.le_of_not_gt fun r => p3 k2 r ⟨c,i2,j2,o2,m2,r2⟩)
    have par : ∃ v i j k, Miembro L H z v ∧ Perfil (Red L H z) v n i j k ∧
        (k1≤k3 ∨ k≤k3) ∧ (j1≤j2 ∨ j≤j2) := by
      rcases h with l|l
      · exact ⟨c,_,_,_,o2,r2,.inl l,.inr (Nat.le_refl _)⟩
      exact ⟨d,_,_,_,o3,r3,.inr (Nat.le_refl _),l⟩
    obtain ⟨v,I,J,K,g,s,c1,c2⟩ := par
    refine ⟨b,v,o1,g,?_⟩
    intro w a h t o
    obtain ⟨i,j,k,u⟩ := e w a
    rcases (u.2.2 h t).mp o with z|⟨u1,z⟩|⟨u1,z⟩|⟨l,u1,z⟩
    · exact .inl (.inl z)
    · have l : i1≤i := Nat.le_of_not_gt fun f => p1 i f ⟨w,j,k,u⟩
      exact .inl ((r1 h t).mpr (.inr (.inl ⟨by omega,z⟩)))
    · have l : j2≤j := Nat.le_of_not_gt fun f => p2 j f ⟨w,i,k,u⟩
      rcases c2 with e|e
      · exact .inl ((r1 h t).mpr (.inr (.inr (.inl ⟨by omega,z⟩))))
      exact .inr ((s h t).mpr (.inr (.inr (.inl ⟨by omega,z⟩))))
    have v1 : k3≤k := Nat.le_of_not_gt fun f => p3 k f ⟨w,i,j,u⟩
    rcases c1 with e|e
    · exact .inl ((r1 h t).mpr (.inr (.inr (.inr ⟨l,by omega,z⟩))))
    exact .inr ((s h t).mpr (.inr (.inr (.inr ⟨l,by omega,z⟩))))
  refine ⟨x,x,a,a,?_⟩
  rintro y m h t (p|⟨i,_,v⟩)
  · exact .inl (.inl p)
  exact .inl (.inl (Classical.byContradiction fun b => u ⟨y,i,t,m,v,b⟩))

theorem techo (L H : Nat) :
    ∃ M, ∀ x, Admite L x → ∀ i, i≤H → iterar i x≤M := by
  induction L with
  | zero => exact ⟨0,fun _ ⟨_,v,_⟩ => by omega⟩
  | succ L ih =>
    obtain ⟨A,u⟩ := ih
    obtain ⟨B,v⟩ := RedSinPlazo.techo (9*L+2) H
    obtain ⟨C,w⟩ := RedSinPlazo.techo (81*L+20) H
    refine ⟨A+B+C,?_⟩
    rintro x ⟨l,g,h⟩ i p
    by_cases d : l<L
    · have := u x ⟨l,d,h⟩ i p
      omega
    have e : l=L := by omega
    subst l
    rcases h with rfl|rfl
    · have := v i p; omega
    have := w i p; omega

theorem acotada (L H : Nat) :
    ∃ M, ∀ x y, Red L H x y → x≤M ∧ y≤M := by
  obtain ⟨M,g⟩ := techo L H
  refine ⟨M,?_⟩
  intro x y h
  induction h with
  | @hoja l x s u p r =>
    obtain ⟨i,h,t⟩ := r
    have d := g x ⟨l,u,p⟩
    exact ⟨d 0 (Nat.zero_le _),
      Nat.le_trans (RelojFuente.limite (positivo (positivoLado p) i) t.1) (d i h)⟩
  | vuelta _ ih => exact ih.symm
  | unir _ _ a b => exact ⟨a.1,b.2⟩

theorem nueva (a : Miembro L H z x) (g : ¬Repite x) :
    ∃ i t, Hoja (iterar i x) t ∧ ¬Red L H z t := by
  obtain ⟨M,u⟩ := acotada L H
  obtain ⟨i,h⟩ := permanencia g M
  obtain ⟨t,v⟩ := hay (positivo (admitePos a.1) i)
  exact ⟨i,t,v,fun p => Nat.not_le_of_lt (h i t (Nat.le_refl _) v.1) (u _ _ p).2⟩

end SincroniaHuellas
#print axioms SincroniaHuellas.dos
#print axioms SincroniaHuellas.nueva
