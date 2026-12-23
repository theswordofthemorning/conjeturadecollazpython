import CodexBRetiradoPrecio

/- Codex B · Enumeración ejecutable de las entradas físicas y de
   las candidatas para cada corte. No produce copias grandes. -/
namespace CodexBListaRamas
open Salidas Reinicios CodexBArbolCima CodexBUmbralArbol CodexBPesoArbol
open CodexBPodaRecord CodexBRecordPrecio CodexBPrecioTecho
variable {b d p k x i y : ℕ}

def hijos (b y : ℕ) : List ℕ :=
  ([2*y] ++ (if y%3=2 then [(2*y-1)/3] else [])).filter (· ≤ b)

theorem mem_hijos : x∈hijos b y ↔ T x=y ∧ x≤b := by
  unfold hijos
  rw [List.mem_filter,decide_eq_true_eq,List.mem_append]
  unfold T
  split_ifs <;> simp <;> omega

def sucesor (z : ℕ × ℕ) := (z.1+1,z.2)

def arbol (b : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0,y => [(0,y)]
  | d+1,y => (0,y)::(hijos b y).flatMap (fun u=>(arbol b d u).map sucesor)

theorem mem_arbol :
    (i,x) ∈ arbol b d y ↔ i≤d ∧ iterar i x=y ∧ ∀ j< i, iterar j x≤b := by
  induction d generalizing y i with
  | zero =>
    cases i with
    | zero => simp [arbol,iterar]
    | succ => simp [arbol]
  | succ d ih =>
    rw [arbol,List.mem_cons,List.mem_flatMap]
    constructor
    · rintro (e|⟨u,m,z⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨by omega,rfl,by simp⟩
      obtain ⟨⟨j,v⟩,w,t⟩ := List.mem_map.mp z
      simp only [sucesor,Prod.mk.injEq] at t
      obtain ⟨rfl,rfl⟩ := t
      obtain ⟨g,l⟩ := mem_hijos.mp m
      obtain ⟨h,f,r⟩ := ih.mp w
      refine ⟨by omega,by rw [CodexBVisita.paso,f,g],?_⟩
      intro a q
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with e|e
      · rw [e,f];exact l
      exact r a e
    rintro ⟨l,m,e⟩
    cases i with
    | zero => exact .inl (by change x=y at m;rw [m])
    | succ i =>
      rw [CodexBVisita.paso] at m
      exact .inr ⟨_,mem_hijos.mpr ⟨m,e i (by omega)⟩,List.mem_map.mpr
        ⟨(i,x),ih.mpr ⟨by omega,rfl,fun j v=>e j (by omega)⟩,rfl⟩⟩

instance precio (x j y i : ℕ) : Decidable (Mejora x j y i) := by
  unfold Mejora
  infer_instance

instance rama (b k p i x : ℕ) : Decidable (Rama b k p i x) := by
  unfold Rama Entrada Record Mayor
  infer_instance

def lista (b k p : ℕ) : List (ℕ × ℕ) :=
  (arbol b b (b+1)).filter (fun z=>decide (Rama b k p z.1 z.2))

theorem mem_lista : (i,x)∈lista b k p ↔ Rama b k p i x := by
  rw [lista,List.mem_filter,decide_eq_true_eq,mem_arbol]
  refine ⟨fun h=>h.2,fun h=>?_⟩
  have f := original h.1
  exact ⟨⟨profundidad f,f⟩,h⟩

end CodexBListaRamas

#print axioms CodexBListaRamas.mem_arbol
#print axioms CodexBListaRamas.mem_lista
