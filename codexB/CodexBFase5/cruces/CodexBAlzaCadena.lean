import CodexBDatosCadena
import CodexBResiduoTrazo

/- Codex B · La lista de orígenes de peso w+2 cambia por una
   traslación exacta al avanzar en el padre. -/
namespace CodexBAlzaCadena
open Salidas Reinicios CodexBCotasCadena CodexBDatosCadena
attribute [local irreducible] T iterar peso
variable {r t x u v j c : ℕ}

theorem eleva (l : j≤16) (r t : ℕ) :
    iterar j (r+589824*t)=iterar j r+3^(peso j r+2)*(2^(16-j)*t) ∧
    peso j (r+589824*t)=peso j r := by
  rw [show 589824*t=2^j*(9*(2^(16-j)*t)) by
    rw [mul_left_comm (2^j),←mul_assoc (2^j),←pow_add,Nat.add_sub_of_le l];ring,
    pow_add,mul_assoc (3^peso j r)]
  exact alzar _ _ _

theorem largo (l : j≤16) (c t : ℕ) :
    2^(18+c)*t=2^(j+c+2)*(2^(16-j)*t) := by
  rw [←mul_assoc,←pow_add,show j+c+2+(16-j)=18+c by omega]

theorem doble (l : j≤16) (r t c u : ℕ) :
    Origen (r+589824*t) j c (u+2^(18+c)*t) ↔ Origen r j c u := by
  obtain ⟨e,p⟩ := eleva l r t
  unfold Origen CodexBTrazo.Trazo
  rw [largo l,e,p,(alzar _ _ _).1,(alzar _ _ _).2]
  constructor
  · rintro ⟨a,b⟩
    rw [b] at a
    exact ⟨Nat.add_right_cancel a,b⟩
  rintro ⟨a,b⟩
  rw [a,b]
  exact ⟨rfl,rfl⟩

theorem reduce (l : j≤16) (p : Origen (r+589824*t) j c v) :
    ∃ u, v=u+2^(18+c)*t ∧ Origen r j c u := by
  have a : 2^(18+c)*t≤v := by
    by_contra! h
    rw [largo l] at h
    have s := CodexBResiduoTrazo.tamano h
    rw [p.1,p.2,(eleva l r t).1,(eleva l r t).2] at s
    omega
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le a
  rw [add_comm] at e
  rw [e,doble l] at p
  exact ⟨u,e,p⟩

theorem sube (l : j≤16) (g : fila r=true) (p : Origen (r+589824*t) j (coste r j) v) :
    Ajuste (r+589824*t) (coste r j) v := by
  obtain ⟨u,rfl,m⟩ := reduce l p
  obtain ⟨e,h,w⟩ := cotas g l m
  refine ⟨e,h,?_⟩
  have a (c : ℕ) : 9*(2^(18+c)*t)=2^(c+2)*(589824*t) := by rw [pow_add,pow_add];ring
  rw [mul_add,add_right_comm,w,a,mul_add (2^(coste r j+2))]
  omega

theorem rango (r j : ℕ) : 2≤coste r j ∧ coste r j≤5 := by
  unfold coste
  split_ifs <;> decide

theorem datos (h : Ajuste x c u) :
    u%2=1 ∧ 2^(c+2)*x≤9*u+15 ∧ 9*u≤2^(c+2)*x+63 := by
  obtain ⟨e,h,t⟩ := h
  have w : e%2=0 ∧ e≤78 := by
    unfold codigos at h
    split_ifs at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;> omega
  have v : 2^(c+2)*x=2*(2^(c+1)*x) := by rw [←mul_assoc,←pow_succ']
  omega

theorem unica (h : Ajuste x c u) (g : Ajuste x c v)
    (a : 9∣u+1) (b : 9∣v+1) : u=v := by
  have s := datos h
  have t := datos g
  omega

end CodexBAlzaCadena
#print axioms CodexBAlzaCadena.doble
#print axioms CodexBAlzaCadena.reduce
#print axioms CodexBAlzaCadena.sube
#print axioms CodexBAlzaCadena.rango
#print axioms CodexBAlzaCadena.datos
#print axioms CodexBAlzaCadena.unica
