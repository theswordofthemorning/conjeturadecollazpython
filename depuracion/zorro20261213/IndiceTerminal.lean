/- Un índice distinguido para cada terminal. La relación es biyectiva
   entre terminales >1 y los índices 1,5,7 módulo 8. -/
import SolasRed
namespace IndiceTerminal
open Salidas VecinasPrefijo TerminalesHuella HuellaPrefijo RedHuellas SolasRed

def Indice (s l : Nat) := 0<s ∧ Terminal s ∧ (s=3*l ∨ s=6*l+1)
def Clases (l : Nat) := l%8=1 ∨ l%8=5 ∨ l%8=7

theorem triple {l F : Nat} (p : FinImpar (3*l) F) : FinImpar (6*l+1) (3*F) := by
  obtain ⟨n,u,r,t,rfl⟩ := p
  refine ⟨n+1,u,?_,t,?_⟩
  · rw [Nat.pow_succ',Nat.mul_assoc]; omega
  rw [Nat.pow_succ',Nat.mul_assoc]

theorem primero {l F : Nat} (f : FinImpar (3*l) F) (g : 0<l) :
    Terminal (3*l) ↔ l%4=1 ∧ F%4=3 := by
  rw [clase (by omega)]
  constructor
  · rintro (e|⟨p,G,q,u⟩)
    · omega
    have := unico f q
    omega
  rintro ⟨e,o⟩
  exact Or.inr ⟨by omega,F,f,o⟩

theorem segundo {l F : Nat} (f : FinImpar (3*l) F) (g : 0<l) :
    Terminal (6*l+1) ↔ l%2=1 ∧ F%4=1 := by
  rw [clase (by omega)]
  constructor
  · rintro (e|⟨p,G,q,u⟩)
    · omega
    have := unico (triple f) q
    omega
  rintro ⟨e,o⟩
  exact Or.inr ⟨by omega,_,triple f,by omega⟩

theorem existe {s : Nat} (g : 0<s) (t : Terminal s) : ∃ l, Indice s l := by
  rcases (clase g).mp t with u|⟨v,_⟩
  · exact ⟨0,g,t,by omega⟩
  rcases v with v|v
  · exact ⟨s/3,g,t,by omega⟩
  exact ⟨s/6,g,t,by omega⟩

theorem indiceUnico {s l j : Nat} (p : Indice s l) (q : Indice s j) : l=j := by
  unfold Indice at p q
  omega

theorem hojaUnica {s t l : Nat} (p : Indice s l) (q : Indice t l) : s=t := by
  obtain ⟨F,f,_⟩ := VecinasPrefijo.existe (3*l)
  obtain ⟨g,r,u⟩ := p
  obtain ⟨h,z,v⟩ := q
  by_cases b : l=0
  · omega
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · rfl
  · rw [primero f (by omega)] at r
    rw [segundo f (by omega)] at z
    omega
  · rw [segundo f (by omega)] at r
    rw [primero f (by omega)] at z
    omega
  · rfl

theorem limite {l F : Nat} (f : FinImpar (3*l) F) (e : l%4=3) :
    F%4=1 ↔ l%8=7 := by
  have h : FinImpar (3*l) (3*((3*l+1)/2)) := ⟨1,(3*l+1)/2,by omega,by omega,rfl⟩
  have := unico f h
  omega

theorem dominio (l : Nat) : (∃ s, 1<s ∧ Indice s l) ↔ Clases l := by
  obtain ⟨F,f,o⟩ := VecinasPrefijo.existe (3*l)
  have b := limite f
  unfold Clases
  constructor
  · rintro ⟨s,g,_,t,rfl|rfl⟩
    · have := (primero f (by omega)).mp t
      omega
    have := (segundo f (by omega)).mp t
    by_cases y : l%4=3
    · have := (b y).mp this.2; omega
    omega
  intro u
  by_cases r : F%4=1
  · exact ⟨6*l+1,by omega,by omega,(segundo f (by omega)).mpr ⟨by omega,r⟩,Or.inr rfl⟩
  have e : l%4=1 := by
    by_cases w : l%4=3
    · have := (b w).mpr (by omega); omega
    omega
  exact ⟨3*l,by omega,by omega,(primero f (by omega)).mpr ⟨e,by omega⟩,Or.inl rfl⟩

theorem contiene {s l : Nat} (p : Indice s l) : Hoja (9*l+2) s := by
  have r : Baja (9*l+2) (6*l+1) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  obtain ⟨g,t,h⟩ := p
  rcases h with rfl|rfl
  · obtain ⟨F,f,_⟩ := VecinasPrefijo.existe (3*l)
    have := (primero f (by omega)).mp t
    have v : Baja (6*l+1) (3*l) :=
      Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,3*F,triple f,by omega⟩))
    exact ⟨unir (uno r) (uno v),t⟩
  exact ⟨uno r,t⟩

theorem minimo {L H k x s l : Nat} (p : Indice s l) (g : k<L)
    (r : Red L H x s) (q : ¬BajaIndice k L H x) :
    k≤l ∧ (l%9=2 → 9*k+2≤l) := by
  have u : Hojas H (9*l+2) s := ⟨0,Nat.zero_le _,contiene p⟩
  constructor
  · refine Nat.le_of_not_gt (fun b => q ⟨l,_,b,Or.inl rfl,?_⟩)
    exact .unir r (.vuelta (.hoja (l:=l) (by omega) (Or.inl rfl) u))
  intro w
  rw [show 9*l+2=81*(l/9)+20 by omega] at u
  refine Nat.le_of_not_gt (fun b => q ⟨l/9,_,by omega,Or.inr rfl,?_⟩)
  exact .unir r (.vuelta (.hoja (l:=l/9) (by omega) (Or.inr rfl) u))

theorem aislada {L H k s l : Nat} (p : Indice s l)
    (v : Hojas H (81*k+20) s) (q : SolaY k L H) :
    L≤l ∧ (l%9=2 → 9*L+2≤l ∨ l=9*k+2) := by
  have u : Hojas H (9*l+2) s := ⟨0,Nat.zero_le _,contiene p⟩
  have c : Cruce H (81*k+20) (9*l+2) :=
    ⟨s,TerminalesHuella.contiene v,TerminalesHuella.contiene u⟩
  refine ⟨Nat.le_of_not_gt (fun b => q.1 l b c),fun h => ?_⟩
  by_cases j : l/9<L
  · rw [show 9*l+2=81*(l/9)+20 by omega] at c
    have := q.2 _ j c
    omega
  omega

#print axioms existe
#print axioms indiceUnico
#print axioms hojaUnica
#print axioms dominio
#print axioms contiene
#print axioms minimo
#print axioms aislada
end IndiceTerminal
