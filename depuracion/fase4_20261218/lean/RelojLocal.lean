import Salidas

/- Recortar toda arista que ya cae por debajo del origen preserva
   la alcanzabilidad desde menores y los dos plazos simultáneos. -/
namespace RelojLocal
open Salidas

abbrev Mapa := Nat → Nat

def ruta (f : Mapa) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (ruta f n x)

def positivo (f : Mapa) := ∀ y, 0<y → 0<f y

def mismaParte (f g : Mapa) (x : Nat) := ∀ y, 0<y →
  f y = g y ∨ (f y < x ∧ g y < x)

def entrada (f : Mapa) (x z d : Nat) := ∃ y i, 0<y ∧ y<x ∧ i≤d ∧ ruta f i y=z

def llega (f : Mapa) (x j d : Nat) :=
  ∃ i, i≤j ∧ entrada f x (ruta f i x) d

def espera (f : Mapa) (x j : Nat) := ¬ ∃ d, entrada f x (ruta f j x) d

def minimo (f : Mapa) (x : Nat) := ∀ j, espera f x j

theorem suma (f : Mapa) (n k x : Nat) :
    ruta f (n+k) x = ruta f k (ruta f n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,ruta,ih,ruta]

theorem clasico (n x : Nat) : ruta T n x=iterar n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ruta,ih,sumar,iterar,iterar]

theorem posT : positivo T := by
  intro y p
  unfold T
  split <;> omega

variable {f g : Mapa} {x y z j d : Nat}

theorem positivo.ruta_pos (p : positivo f) (v : 0<y) (i : Nat) : 0<ruta f i y := by
  induction i with
  | zero => exact v
  | succ i ih => exact p _ ih

theorem mismaParte.sim (h : mismaParte f g x) : mismaParte g f x := by
  intro y p
  rcases h y p with e|e
  · exact Or.inl e.symm
  exact Or.inr e.symm

theorem anadir (a : entrada g x z d) : entrada g x (g z) (d+1) := by
  obtain ⟨u,i,p,q,t,rfl⟩:=a
  exact ⟨u,i+1,p,q,by omega,rfl⟩

theorem prefijo (p : positivo f) (h : mismaParte f g x) (v : 0<y) (i : Nat) :
    ruta f i y = ruta g i y ∨ entrada g x (ruta f i y) i := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have u:=p.ruta_pos v i
    rcases h _ u with e|e
    · rw [ruta,ruta,e]
      rcases ih with a|a
      · exact Or.inl (congrArg g a)
      exact Or.inr (anadir a)
    exact Or.inr ⟨_,0,p _ u,e.1,by omega,rfl⟩

theorem mismo_destino (p : positivo f) (h : mismaParte f g x)
    (a : entrada f x z d) : entrada g x z d := by
  obtain ⟨y,i,v,u,r,rfl⟩:=a
  rcases prefijo p h v i with e|⟨y,k,b,c,t,f⟩
  · exact ⟨y,i,v,u,r,e.symm⟩
  exact ⟨y,k,b,c,by omega,f⟩

theorem origen (q : positivo g) (h : mismaParte f g x)
    (v : 0<x) (i : Nat) :
    ruta f i x = ruta g i x ∨ llega g x i d := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rcases ih with e|⟨t,s,a⟩
    · rw [ruta,ruta,e]
      have u:=q.ruta_pos v i
      rcases h _ u with b|b
      · exact Or.inl b
      exact Or.inr ⟨i+1,Nat.le_refl _,_,0,q _ u,b.2,by omega,rfl⟩
    exact Or.inr ⟨t,by omega,a⟩

theorem transporta (p : positivo f) (q : positivo g) (h : mismaParte f g x)
    (v : 0<x) (r : llega f x j d) : llega g x j d := by
  obtain ⟨i,u,a⟩:=r
  rcases origen (d:=d) q h v i with e|⟨t,s,b⟩
  · rw [e] at a
    exact ⟨i,u,mismo_destino p h a⟩
  exact ⟨t,by omega,b⟩

theorem plazos (p : positivo f) (q : positivo g) (h : mismaParte f g x)
    (v : 0<x) : llega f x j d ↔ llega g x j d :=
  ⟨transporta p q h v,transporta q p h.sim v⟩

theorem libre : (∃ d, llega f x j d) ↔ ¬ espera f x j := by
  constructor
  · rintro ⟨d,i,u,y,k,w,e,_,a⟩ p
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le u
    exact p ⟨k+t,y,k+t,w,e,Nat.le_refl _,by rw [suma,suma,a]⟩
  intro p
  obtain ⟨d,h⟩:=Classical.byContradiction p
  exact ⟨d,j,Nat.le_refl _,h⟩

theorem reloj (p : positivo f) (q : positivo g) (h : mismaParte f g x)
    (v : 0<x) : espera f x j ↔ espera g x j := by
  have e : (∃ d, llega f x j d) ↔ (∃ d, llega g x j d) :=
    exists_congr fun _ => plazos p q h v
  rw [libre,libre] at e
  exact ⟨fun a=>Classical.byContradiction (fun b=>e.mpr b a),
         fun b=>Classical.byContradiction (fun a=>e.mp a b)⟩

#print axioms clasico
#print axioms mismo_destino
#print axioms plazos
#print axioms reloj
end RelojLocal
