import Std

/-! Enumeración exacta de los huecos, del último al primero.
    Cada composición de total d pesa 1/2^d. -/
namespace SaltoTernario

def subir : List Nat → List Nat
  | [] => []
  | e::t => (e+1)::t

def huecos : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => []
  | j+1, d+1 =>
    (huecos j d).map (List.cons 1) ++ (huecos (j+1) d).map subir

def Positivos (t : List Nat) : Prop := ∀ e, e ∈ t → 0 < e

theorem positivo (e : Nat) (t : List Nat) :
    Positivos (e::t) ↔ 0 < e ∧ Positivos t := by
  simp [Positivos]

theorem correcto (j d : Nat) (t : List Nat) :
    t ∈ huecos j d ↔ t.length = j ∧ t.sum = d ∧ Positivos t := by
  induction d generalizing j t with
  | zero =>
    cases j <;> cases t with
    | nil => simp [huecos,Positivos]
    | cons e t => simp [huecos,positivo] <;> omega
  | succ d ih =>
    cases j with
    | zero => cases t <;> simp [huecos]
    | succ j =>
      rw [huecos,List.mem_append]
      constructor
      · rintro (p|p)
        · obtain ⟨u,q,rfl⟩ := List.mem_map.mp p
          obtain ⟨a,b,c⟩ := (ih j u).mp q
          simp [a,b,c,positivo,Nat.add_comm]
        · obtain ⟨u,q,rfl⟩ := List.mem_map.mp p
          obtain ⟨a,b,c⟩ := (ih (j+1) u).mp q
          cases u with
          | nil => simp at a
          | cons e u =>
            simp only [List.length_cons,List.sum_cons] at a b
            have hh := ((positivo e u).mp c).2
            simp only [subir,List.length_cons,List.sum_cons,positivo]
            exact ⟨a,by omega,by omega,hh⟩
      · cases t with
        | nil => simp
        | cons e t =>
          simp only [List.length_cons,List.sum_cons,positivo]
          rintro ⟨a,b,c,f⟩
          by_cases z : e=1
          · subst e
            exact .inl (List.mem_map.mpr ⟨t,(ih j t).mpr ⟨by omega,by omega,f⟩,rfl⟩)
          · refine .inr (List.mem_map.mpr ⟨(e-1)::t,(ih (j+1) _).mpr ?_,?_⟩)
            · simp only [List.length_cons,List.sum_cons,positivo]
              exact ⟨a,by omega,by omega,f⟩
            · simp [subir,Nat.sub_add_cancel c]

theorem mapa {f : List Nat → List Nat} (hf : ∀ x y, f x = f y → x = y)
    {l : List (List Nat)} (p : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x t ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih b⟩
    intro h
    obtain ⟨y,c,e⟩ := List.mem_map.mp h
    exact a ((hf y x e) ▸ c)

theorem distintos (j d : Nat) : (huecos j d).Nodup := by
  induction d generalizing j with
  | zero => cases j <;> simp [huecos]
  | succ d ih =>
    cases j with
    | zero => simp [huecos]
    | succ j =>
      rw [huecos,List.nodup_append]
      refine ⟨mapa (by intro x y; simp) (ih j),mapa ?_ (ih (j+1)),?_⟩
      · intro x y
        cases x <;> cases y <;> simp [subir]
      · intro a ha b hb
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
        have p := ((correcto _ _ _).mp hy).2.2
        cases y with
        | nil => simp [subir]
        | cons e y =>
          have u := ((positivo e y).mp p).1
          simp [subir]
          omega

/-- a representa el inverso de dos en el módulo elegido.
    La identidad de conteo funciona para cualquier a. -/
def valor (a : Nat) : List Nat → Nat
  | [] => 0
  | e::t => valor a t + 3^t.length * a^(e+t.sum)

theorem aparta {j d : Nat} {u : List Nat} (p : u ∈ huecos (j+1) d) (a : Nat) :
    valor a u = valor a u.tail + 3^j * a^d := by
  obtain ⟨s,t,_⟩ := (correcto _ _ _).mp p
  cases u with
  | nil => simp at s
  | cons e u =>
    simp only [List.length_cons,Nat.succ.injEq,List.sum_cons] at s t
    simp only [valor,List.tail_cons,s,t]

def cuenta (a M y j d : Nat) :=
  (huecos j d).countP (fun l => decide (valor a l % M = y))

def trasladada (a M y j d : Nat) :=
  (huecos (j+1) d).countP (fun l => decide (valor a l.tail % M = y))

theorem ultimo (l : List Nat) : (subir l).tail = l.tail := by
  cases l <;> rfl

/-- Identidad de masas tras multiplicar por 2^d. -/
theorem salto (a M y j d : Nat) :
    trasladada a M y j (d+1) = cuenta a M y j d + trasladada a M y j d := by
  unfold trasladada cuenta
  rw [huecos,List.countP_append,List.countP_map,List.countP_map]
  congr 1
  exact List.countP_congr (by intro l _; simp [ultimo])

#print axioms correcto
#print axioms distintos
#print axioms aparta
#print axioms salto
end SaltoTernario
