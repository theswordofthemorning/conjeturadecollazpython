import CodexBAvocetasEliminacion

/- Codex B · R633 · Avocetas. Las diferencias entre todas las escalas de la tabla dejan una sola fila. -/
namespace CodexBAvocetasTriangulo
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion

abbrev Escalas := ℕ → ℕ

def primer (n : ℕ) (a : Escalas) : List ℕ :=
  (List.range (n+1)).map (fun j => a (j+1)-a 0)

def saltos : ℕ → Escalas → List ℕ
  | 0, _ => []
  | n+1, a => primer n a ++ saltos n (sigue a)

def inicio : ℕ → Escalas → ℕ
  | 0, _ => 0
  | n+1, a => a 0 + inicio n (sigue a)

def Crece (n : ℕ) (a : Escalas) := ∀ i j, i<j → j≤n → a i<a j

def Cubre (n X N : ℕ) (a : Escalas) (F : Tabla) :=
  ∀ j≤n, ∀ i<N, lee n F (X*a j) i=false

variable {a : Escalas} {n X N : ℕ} {F : Tabla}

theorem menor (h : Crece (n+1) a) : Crece n (sigue a) :=
  fun i j u v=>h (i+1) (j+1) (by omega) (by omega)

theorem positivos (h : Crece n a) : Positiva (saltos n a) := by
  induction n generalizing a with
  | zero => simp [saltos,Positiva]
  | succ n ih =>
    intro x t
    rw [saltos,List.mem_append] at t
    rcases t with u|u
    · obtain ⟨j,g,rfl⟩ := List.mem_map.mp u
      have v := List.mem_range.mp g
      exact Nat.sub_pos_of_lt (h 0 (j+1) (by omega) (by omega))
    exact ih (menor h) x u

def recorte (n X : ℕ) (a : Escalas) (F : Tabla) : Tabla :=
  fun j => cadena (por X (primer n a)) (tras (X*a 0) (cociente n F (X*a 0) j))

theorem baja (h : Crece (n+1) a) (e : Cubre (n+1) X N a F) :
    Cubre n X (N-X*(primer n a).sum) (sigue a) (recorte n X a F) := by
  intro j g i u
  unfold recorte
  rw [actua,desplaza]
  have s := h 0 (j+1) (by omega) (by omega)
  have d := elimina (Nat.mul_le_mul_left X s.le) (e 0 (by omega)) (e (j+1) (by omega))
  have p : X*a (j+1)-X*a 0 ∈ por X (primer n a) := by
    refine List.mem_map.mpr ⟨a (j+1)-a 0,?_,Nat.mul_sub ..⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  exact contiene p d i (by rw [suma_por];omega)

theorem queda (h : Crece n a) (e : Cubre n X N a F) :
    Nula (por X (saltos n a)) (tras (X*inicio n a) (F n)) N := by
  induction n generalizing a F N with
  | zero =>
    intro i t
    simp only [saltos,por,List.map_nil,List.sum_nil,add_zero] at t
    simpa only [saltos,por,List.map_nil,cadena,inicio,mul_zero,tras,zero_add]
      using (show F 0 i=false from e 0 le_rfl i t)
  | succ n ih =>
    intro i t
    rw [suma_por,saltos,List.sum_append,mul_add] at t
    have q := ih (menor h) (baja h e) i (by rw [suma_por]; omega)
    unfold recorte at q
    rw [ultimo,corre] at q
    rw [saltos,inicio,mul_add,por,List.map_append,componen]
    have eq (g : Fila) (s t : ℕ) : tras t (tras s g) = tras (s+t) g := by
      funext j; unfold tras;rw [add_assoc]
    rw [eq] at q
    exact q

end CodexBAvocetasTriangulo
#print axioms CodexBAvocetasTriangulo.menor
#print axioms CodexBAvocetasTriangulo.positivos
#print axioms CodexBAvocetasTriangulo.baja
#print axioms CodexBAvocetasTriangulo.queda
