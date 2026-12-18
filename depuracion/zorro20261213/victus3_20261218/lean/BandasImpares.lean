import IntervaloImpar
namespace BandasImpares
open AdelantoImpar IntervaloImpar

def fecha (a h : Nat) : Nat :=
  if (a=51327 ∧ 15≤h) ∨ (a=125055 ∧ 16≤h) then 4
  else match a%9 with
    | 1 => 4
    | 0 => if (a+1)%2^(h-1)=0 then 7 else 6
    | 6 => if (a+1)%2^(h-1)=0 then 9 else 4
    | _ => 6

abbrev Grupo := Nat × List Tramo

def acierta (a h : Nat) (f : Tramo) : Bool :=
  decide (f.iz≤h ∧ h≤f.de ∧ f.d=fecha a h ∧ f.z.p=3^(f.d-2))

def bueno (g : Grupo) : Bool :=
  g.2.all (verificar g.1) &&
    (List.range 16).all (fun k => g.2.any (acierta g.1 (k+1)))

theorem agrega {l r : List Grupo} (u : l.all bueno=true) (v : r.all bueno=true) :
    (l++r).all bueno=true := by rw [List.all_append,u,v]; rfl

def Comprobado (a h : Nat) (f : Tramo) : Prop :=
  f.d=fecha a h ∧ f.z.p=3^(f.d-2) ∧ (∃ t, Cumple (a+M*t) h f.d) ∧
  ∀ v, Minimo (a+M*v) h f.d ∧ (Cumple (a+M*v) h f.d ↔ Admitido f.z v)

theorem resultado {l : List Grupo} {a h : Nat} (ok : l.all bueno=true)
    (ha : a ∈ l.map Prod.fst) (p : 1≤h) (q : h≤16) :
    ∃ g ∈ l, g.1=a ∧ ∃ f ∈ g.2, Comprobado a h f := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
  have r := List.all_eq_true.mp ok g hg
  simp only [bueno,Bool.and_eq_true] at r
  have in16 : h-1 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have caso := List.all_eq_true.mp r.2 _ in16
  rw [show h-1+1=h by omega] at caso
  obtain ⟨f,hf,c⟩ := List.any_eq_true.mp caso
  simp only [acierta,decide_eq_true_eq] at c
  obtain ⟨b,e,d,t⟩ := c
  have ver := List.all_eq_true.mp r.1 f hf
  exact ⟨g,hg,rfl,f,hf,d,t,existe ver b e,caracterizacion ver b e⟩

end BandasImpares
#print axioms BandasImpares.resultado
