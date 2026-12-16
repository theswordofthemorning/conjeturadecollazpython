/- De cada meta se vuelve al otro predecesor. -/
import MetasCuarto
namespace VueltaCuarto
open Salidas RachaDerecha DosTrasRacha PredecesorSalida CuartoRacha MetasCuarto

theorem por_uno {k a : Nat} (r : k%16=12) (p : a=18*k+2 ∨ a=54*k+8) :
    8*iterar 4 a=27*k+4 := by
  have h : 2*T (T a)=27*k+4 := by unfold T; split <;> split <;> omega
  have l : 4*T (T (T a))=27*k+4 := by
    change 4*T (T (T a))=_
    generalize T (T a)=z at h ⊢
    unfold T; split <;> omega
  change 8*T (T (T (T a)))=_
  generalize T (T (T a))=z at l ⊢
  unfold T; split <;> omega

theorem por_par {a G : Nat} (r : G%8=0) (p : a=G) :
    8*iterar 3 a=G := by
  change 8*T (T (T a))=_
  unfold T
  split <;> split <;> split <;> omega

theorem por_nueve {k a G : Nat} (r : G%16=9)
    (p : a=2*G+2 ∨ (G=81*k+21 ∧ a=54*k+14)) :
    8*iterar 4 a=3*G+5 := by
  have h : 2*T (T a)=G+1 := by unfold T; split <;> split <;> omega
  change 8*T (T (T (T a)))=_
  generalize T (T a)=z at h ⊢
  unfold T; split <;> split <;> omega

theorem unir {k A s j a b : Nat} (x : Sitio k A) (p : iterar j A=a)
    (h : iterar (s+3) (81*k+20)=b) (r : a≠b) (q : T a=T b) :
    Entrada k A s (j+1) := by
  refine ⟨x,?_,fun _ => ?_⟩
  · rw [show s+4=s+3+1 by omega,sumar (s+3) 1,sumar j 1,p,h]
    exact q
  rw [Nat.add_sub_cancel,p,h]
  exact r

theorem suficientes {k s F G A j : Nat} (e : Rama k s F) (b : Escala F G)
    (a : Sitio k A) (p : Metas k s F G A j) : Entrada k A s j := by
  obtain ⟨B,w,u,r⟩ := valor e
  rw [← unico b w] at u r
  have f := dos_pasos u r
  rcases p with ⟨m,_,y,z,c,d,rfl,p⟩|⟨m,h⟩|⟨m,d,rfl,p⟩
  · have t : 8*iterar (s+3) (81*k+20)+1=G := by omega
    have l := por_uno c p
    rw [← sumar] at l
    apply unir (j:=d+4) a rfl rfl
    · omega
    unfold T; split <;> split <;> omega
  · have t : 8*iterar (s+3) (81*k+20)+1=G := by omega
    obtain ⟨v,e1,l⟩ : ∃ v, j=v+1 ∧ 8*iterar v A=3*G+5 := by
      rcases h with ⟨d,rfl,p⟩|⟨d,rfl,p⟩
      · exact ⟨d+3,rfl,by rw [sumar]; exact por_par (by omega) p⟩
      exact ⟨d+4,rfl,by rw [sumar]; exact por_nueve m p⟩
    subst j
    apply unir (j:=v) a rfl rfl
    · omega
    unfold T; split <;> split <;> omega
  have t : 8*iterar (s+3) (81*k+20)=3*G+1 := by omega
  have l : 8*iterar (d+3) A=9*G+11 := by rw [sumar]; exact por_par (by omega) p
  apply unir (j:=d+3) a rfl rfl
  · omega
  unfold T; split <;> split <;> omega

theorem exacta {k s F G A j : Nat} (e : Rama k s F) (b : Escala F G) :
    Entrada k A s j ↔ Sitio k A ∧ Metas k s F G A j :=
  ⟨fun p => ⟨p.1,necesarias e b p⟩, fun p => suficientes e b p.1 p.2⟩

#print axioms exacta
end VueltaCuarto
