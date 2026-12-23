import CodexBCopiasRejilla

/- Codex B · En la rejilla de denominador d primo con seis,
   el encuentro simultáneo desde dos bloques alineados de pesos
   consecutivos caracteriza los puntos enteros. -/
namespace CodexBDosPesos
open Salidas (iterar)
open CodexBAlineacion (llega Brazo Par consecutivos)
open CodexBCopiasRejilla (entero)
variable {d x z a b j p L : ℕ}

def Coinciden (d x L B : ℕ) :=
  ∃ W, ∀ p≥W, ∃ H, ∀ j≥H, ∃ a>d*B, ∃ b>d*B,
  ∀ i≤L, Par d j p (a+d*i) (b+d*i) (llega d j x)

theorem filas (o : Odd d) (f : 0<x) (L B : ℕ) :
    Coinciden d (d*x) L B := by
  have g : 0<d := by obtain ⟨c,h⟩ := o;omega
  obtain ⟨W,u⟩ := CodexBFilasDescenso.fase f (by decide : 0<1) L B 0
  refine ⟨W,fun p l=>?_⟩
  obtain ⟨H,U⟩ := u p l
  obtain ⟨K,V⟩ := u (p+1) (by omega)
  refine ⟨H+K,fun j r=>?_⟩
  obtain ⟨a,h,_,A⟩ := U j (by omega)
  obtain ⟨b,i,_,E⟩ := V j (by omega)
  refine ⟨d*a,Nat.mul_lt_mul_of_pos_left h g,d*b,Nat.mul_lt_mul_of_pos_left i g,
    fun k t=>?_⟩
  have q := entero o (A k t 0 (by decide))
  have s := entero o (E k t 0 (by decide))
  have H₁ : llega d j (d*x)=d*iterar j x :=
    (entero o (⟨rfl,rfl⟩ : CodexBTrazo.Trazo j (Reinicios.peso j x) x
      (iterar j x))).1
  rw [one_mul,zero_add,mul_add] at q s
  rw [H₁]
  refine ⟨q,s,?_⟩
  rw [←mul_add,←mul_add]
  simp [Nat.ModEq]

theorem equivale (o : Odd d) (c : d.Coprime 3) (f : 0<x) (L B : ℕ) :
    Coinciden d x L B ↔ d∣x := by
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨j,k⟩ := h W le_rfl
    obtain ⟨a,_,b,_,r⟩ := k j le_rfl
    exact (CodexBAlineacion.entero o c).mp (consecutivos o (r 0 (by omega)))
  rintro ⟨y,rfl⟩
  exact filas o (Nat.pos_of_mul_pos_left f) L B

theorem detecta (o : Odd d) (c : d.Coprime 3) (f : 0<x) :
    (∃ j p a b, Par d j p a b (llega d j x)) ↔ d∣x := by
  constructor
  · rintro ⟨j,p,a,b,e⟩
    exact (CodexBAlineacion.entero o c).mp (consecutivos o e)
  intro t
  obtain ⟨p,u⟩ := (equivale o c f 0 0).mpr t
  obtain ⟨j,k⟩ := u p le_rfl
  obtain ⟨a,_,b,_,r⟩ := k j le_rfl
  exact ⟨j,p,_,_,r 0 le_rfl⟩

end CodexBDosPesos
#print axioms CodexBDosPesos.filas
#print axioms CodexBDosPesos.equivale
#print axioms CodexBDosPesos.detecta
