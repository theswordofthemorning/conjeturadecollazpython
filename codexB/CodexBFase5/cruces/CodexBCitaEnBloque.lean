import CodexBPendientePorCita

/- Codex B · Desde un umbral explícito una cita de fechas libres
   equivale a una igualdad de fórmulas en el corte ajustado.
   Si las formas iniciales difieren, cada bloque tiene huecos. -/
namespace CodexBCitaEnBloque
open Salidas Reinicios Finset CodexBPendientesImpares CodexBFormaReducida
open CodexBHuecosBinomiales CodexBPendientePorCita
attribute [local irreducible] T iterar peso
variable {x y a b i j D d e n M L k : ℕ}

noncomputable def aciertos (D x A y B M L : ℕ) : Finset ℕ := by
  classical
  exact (range (2^L)).filter (fun r=>Cita D (x+A*(M+r)) (y+B*(M+r)))

theorem mem {A B r : ℕ} :
    r∈aciertos D x A y B M L ↔ r<2^L ∧ Cita D (x+A*(M+r)) (y+B*(M+r)) := by
  simp [aciertos]

theorem ajusta (x a d n L : ℕ) :
    forma (d+L) (x+2^d*a*n) a =
    forma L ((forma d x a).1+(forma d x a).2*n) (forma d x a).2 := by
  simp only [forma,sumar,Cota.sumaPeso,mul_assoc (2^d),(alzar _ _ _).1,(alzar _ _ _).2]
  rw [pow_add,mul_comm (3^peso d x) (3^_)]
  simp only [mul_assoc]

theorem alinea_bloque (p : Odd a) (q : Odd b) (l : umbral x y D≤n)
    (s : D-max d e≤L) (h : Cita D (x+2^d*a*n) (y+2^e*b*n)) :
    Une L (forma d x a).1 (forma d x a).2 (forma e y b).1 (forma e y b).2 n := by
  have v := traslada p q l h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [Une,←ajusta,←ajusta,←add_assoc d,←add_assoc e]
  exact CodexBPendientePorCita.alarga v _

theorem exacta (p : Odd a) (q : Odd b) (l : umbral x y (max d e+L)≤n) :
    Cita (max d e+L) (x+2^d*a*n) (y+2^e*b*n) ↔
    Une L (forma d x a).1 (forma d x a).2 (forma e y b).1 (forma e y b).2 n := by
  refine ⟨alinea_bloque p q l (by omega),?_⟩
  intro h
  rw [Une,←ajusta,←ajusta] at h
  exact ⟨d+L,by omega,e+L,by omega,congrArg Prod.fst h⟩

theorem impar (p : Odd a) (d x : ℕ) : Odd (forma d x a).2 :=
  ((by decide : Odd (3:ℕ)).pow).mul p

theorem bloque (p : Odd a) (q : Odd b) (v : forma d x a≠forma e y b)
    (l : umbral x y D≤M) (s : D-max d e≤L) (k : ℕ) :
    #(aciertos D x (2^d*a) y (2^e*b) M L)+L.choose k≤2^L := by
  let u := forma d x a
  let w := forma e y b
  have h : u.1+u.2*M≠w.1+w.2*M ∨ u.2≠w.2 := by
    by_contra! f
    have g := f.1
    rw [f.2] at g
    exact v (Prod.ext (Nat.add_right_cancel g) f.2)
  have t := limite (impar p d x) (impar q e y) h L k
  apply le_trans _ t
  apply Nat.add_le_add_right
  apply card_le_card
  intro r g
  obtain ⟨z,b⟩ := mem.mp g
  have c := alinea_bloque p q (l.trans (Nat.le_add_right _ r)) s b
  rw [Une,mul_add,mul_add (forma e _ _).2,←add_assoc,←add_assoc] at c
  exact mem_filter.mpr ⟨mem_range.mpr z,c⟩

theorem detecta (p : Odd a) (q : Odd b) (l : umbral x y D≤M) (s : D-max d e≤L)
    (g : 2^L < #(aciertos D x (2^d*a) y (2^e*b) M L)+L.choose k) :
    Acotada x (2^d*a) y (2^e*b) :=
  (CodexBFormaReducida.exacta p q).mpr (by
    by_contra v
    exact g.not_ge (bloque p q v l s _))

end CodexBCitaEnBloque
#print axioms CodexBCitaEnBloque.ajusta
#print axioms CodexBCitaEnBloque.alinea_bloque
#print axioms CodexBCitaEnBloque.exacta
#print axioms CodexBCitaEnBloque.bloque
#print axioms CodexBCitaEnBloque.detecta

