import CodexBMenorAfin
import CodexBResiduoTrazo

/- Codex B · Entre los socios de z + 3^w n se minimiza primero
   el paso A y después el inicio m. Un solo par por forma reducida. -/
namespace CodexBMenorPaso
open Salidas Reinicios CodexBMenorAfin CodexBReduccionClasica
attribute [local irreducible] T iterar peso
variable {z w m A y B d n : ℕ}

def Ruta (z w y B : ℕ) :=
  ∃ d, iterar d y=z ∧ peso d y≤w ∧ B=2^d*3^(w-peso d y)
def Barato (z w A : ℕ) := ∀ y B, Ruta z w y B → A≤B
def Elegida (z w m A : ℕ) :=
  Ruta z w m A ∧ Barato z w A ∧ ∀ y, Ruta z w y A → m≤y

theorem positiva (g : Ruta z w y B) : 0<B := by
  obtain ⟨d,_,_,rfl⟩ := g
  positivity

theorem recta : Ruta z w y B ↔ 0<B ∧ Clasica y B z (3^w) := by
  exact ⟨fun g=>⟨positiva g,(inversa (positiva g)).mpr g⟩,fun h=>(inversa h.1).mp h.2⟩

theorem identidad (z w : ℕ) : Ruta z w z (3^w) :=
  ⟨0,by rw [iterar],by rw [peso];omega,by simp [peso]⟩

theorem existe (z w : ℕ) : ∃ m A, Elegida z w m A := by
  classical
  have r : ∃ A, ∃ m, Ruta z w m A := ⟨_,_,identidad z w⟩
  have s := Nat.find_spec r
  exact ⟨Nat.find s,Nat.find r,Nat.find_spec s,
    fun y B g=>Nat.find_min' r ⟨y,g⟩,fun y h=>Nat.find_min' s h⟩

theorem unica (g : Elegida z w m A) (h : Elegida z w y B) : m=y ∧ A=B := by
  have v := le_antisymm (g.2.1 y B h.1) (h.2.1 m A g.1)
  subst B
  exact ⟨le_antisymm (g.2.2 _ h.1) (h.2.2 _ g.1),rfl⟩

theorem inferior (r : Ruta z w m A) : 3^w*m≤A*z := by
  obtain ⟨d,t,s,rfl⟩ := r
  have p := Nat.mul_le_mul_left (3^(w-peso d m)) (BasesPadres.cota d m)
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel s,t,←mul_assoc,mul_comm (3^_) (2^d)] at p
  exact p

theorem cotas (g : Elegida z w m A) : m≤z ∧ A≤3^w := by
  have t := g.2.1 _ _ (identidad z w)
  exact ⟨Nat.le_of_mul_le_mul_left ((inferior g.1).trans (Nat.mul_le_mul_right _ t)) (by positivity),t⟩

theorem largo (g : Elegida z w m A)
    (b : A=2^d*3^(w-peso d m)) : d≤2*w := by
  have l := (cotas g).2
  have e : 2^d≤2^(2*w) := calc
    _ ≤ A := b ▸ Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ 3^w := l
    _ ≤ 2^(2*w) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e

end CodexBMenorPaso
#print axioms CodexBMenorPaso.recta
#print axioms CodexBMenorPaso.existe
#print axioms CodexBMenorPaso.unica
#print axioms CodexBMenorPaso.inferior
#print axioms CodexBMenorPaso.cotas
#print axioms CodexBMenorPaso.largo
