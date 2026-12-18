import Corte

/-! Parte finita de la construcción de grupos. El tope h en las listas
recortadas es arbitrario. En G59 se usa h = 58. -/
namespace Fragmentos
open Salidas IdentidadBase RedBase Corte
open scoped Classical
noncomputable section

variable {N h m a b x y z Y : Nat}

def Llega (x y : Nat) := ∃ i, iterar i x = y
def Sale (N h x z : Nat) := ¬ En N h z ∧ ∃ i, andar N h i x = z
def Visible (N h a x : Nat) :=
  ∃ b, b < N ∧ Juntos N h a b ∧ Visita (h+1) b x
def Candidato (N h a x : Nat) :=
  0 < x ∧ (Visible N h a x ∨ (x % 2 = 1 ∧ Visible N h a (T x)))
def Minimo (N h a m : Nat) :=
  Candidato N h a m ∧ ∀ x, Candidato N h a x → m ≤ x
def SinMenor (m Y : Nat) :=
  ∀ x, 0 < x → Llega x Y → m ≤ x
def Hasta (N h x y : Nat) :=
  ∃ j, iterar j x = y ∧ ∀ i, i < j → En N h (iterar i x)

theorem Llega.trans (p : Llega x y) (q : Llega y z) : Llega x z := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,e⟩ := q
  exact ⟨i+j, by rwa [sumar]⟩

theorem Hasta.cruce (p : Hasta N h x y) : Cruce N h x y := by
  obtain ⟨j,e,q⟩ := p
  exact ⟨j,0,(recorre j q).trans e⟩

theorem Sale.hereda (p : Sale N h x z) (q : Cruce N h x y) : Sale N h y z := by
  obtain ⟨f,i,e⟩ := p
  have u : Cruce N h z x := ⟨0,i,e.symm⟩
  obtain ⟨k,l,r⟩ := u.trans q
  exact ⟨f,l,r.symm.trans (fijo f k)⟩

theorem camino (i : Nat) (x : Nat) : Llega x (andar N h i x) := by
  induction i generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    rw [andar,Corte.paso]
    split
    · obtain ⟨j,p⟩ := ih (T x)
      exact ⟨j+1,p⟩
    · exact ih x

theorem Sale.llega (p : Sale N h x z) : Llega x z := by
  obtain ⟨_,i,rfl⟩ := p
  exact camino i x

theorem primera (p : Llega x Y) (q : ¬ En N h Y) :
    ∃ z, Sale N h x z ∧ Llega z Y := by
  obtain ⟨t,rfl⟩ := p
  induction t generalizing x with
  | zero => exact ⟨x,⟨q,0,rfl⟩,0,rfl⟩
  | succ t ih =>
    by_cases e : En N h x
    · obtain ⟨z,hz,v⟩ := ih (x:=T x) q
      exact ⟨z,hz.hereda ⟨0,1,by change T x = Corte.paso N h x; rw [Corte.paso,if_pos e]⟩,v⟩
    · exact ⟨x,⟨e,0,rfl⟩,t+1,rfl⟩

theorem misma_salida (p : Sale N h (X a) z) (v : Visible N h a x) :
    Sale N h x z := by
  obtain ⟨b,hb,c,i,hi,e⟩ := v
  exact p.hereda ((Corte.conserva c).trans ⟨i,0,(inicial hb hi).trans e⟩)

theorem candidato_llega (p : Sale N h (X a) z) (v : Candidato N h a x) :
    Llega x z := by
  rcases v.2 with u | ⟨_,u⟩
  · exact (misma_salida p u).llega
  · exact Llega.trans (y:=T x) ⟨1,rfl⟩ (misma_salida p u).llega

theorem indice_llega (p : Sale N h (X a) z) (c : Juntos N h a b) :
    Llega (n b) z :=
  Llega.trans ⟨16,entrada b⟩ (p.hereda (Corte.conserva c)).llega

/-- Un destino alto protegido fuerza un mínimo visible del mismo valor.
    La órbita puede reingresar después de su primera salida. -/
theorem etiqueta (im : m % 2 = 1) (ini : En N h (T m))
    (p : Llega (T m) Y) (q : ¬ En N h Y) (r : SinMenor m Y) :
    ∃ a z, a < N ∧ Sale N h (X a) z ∧ Llega z Y ∧
      Minimo N h a m ∧ (∀ b, Juntos N h a b → m ≤ n b) ∧
      Cruce N h (X a) (T m) := by
  obtain ⟨a,ha,i,hi,e⟩ := ini
  have c : Cruce N h (X a) (T m) :=
    ⟨i,0,(inicial ha (h:=h) (by omega)).trans e⟩
  obtain ⟨z,s,v⟩ := primera p q
  have t := s.hereda (show Cruce N h (T m) (X a) from
    ⟨0,i,((inicial ha (h:=h) (by omega)).trans e).symm⟩)
  refine ⟨a,z,ha,t,v,⟨⟨by omega,.inr ⟨im,a,ha,.refl _,i,by omega,e⟩⟩,?_⟩,?_,c⟩
  · exact fun x u => r x u.1 ((candidato_llega t u).trans v)
  · exact fun b b' => r (n b) (by unfold n; omega) ((indice_llega t b').trans v)

/-- En el piloto, el índice original es la raíz y el grupo es pendiente. -/
theorem pendiente (ha : a < N) (hb : b < N)
    (c : Cruce N h (X a) (T (n b)))
    (p : Hasta N h (T (n b)) (X b)) (m₀ : Minimo N h a (n b))
    (f : ∀ t, Juntos N h a t → n b ≤ n t) :
    Juntos N h a b ∧ (∀ t, Juntos N h a t → b ≤ t) ∧
      (∀ x, Candidato N h a x → n b ≤ x) := by
  refine ⟨(Corte.exacta ha hb).mpr (c.trans p.cruce),?_,m₀.2⟩
  intro t u
  have w := f t u
  unfold n at w
  omega

def indices (N h a : Nat) : List Nat :=
  (List.range N).filter (fun b => decide (Juntos N h a b))

def sitios (h : Nat) (l : List Nat) : List Nat :=
  l.flatMap fun b => (List.range (h+1)).map fun i => iterar i (X b)

theorem longitud (h : Nat) (l : List Nat) :
    (sitios h l).length = (h+1)*l.length := by
  induction l with
  | nil => simp [sitios]
  | cons a l ih =>
    unfold sitios at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem cuenta {l r : List Nat} (p : l.Nodup) (q : ∀ x, x ∈ l → x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨f,d⟩ := List.nodup_cons.mp p
    have u := q x List.mem_cons_self
    have v := ih (r:=r.erase x) d (by
      intro y hy
      have nxy : y ≠ x := by
        intro e
        subst y
        exact f hy
      exact (List.mem_erase_of_ne nxy).mpr (q y (List.mem_cons_of_mem x hy)))
    have hr : r.length > 0 := List.length_pos_of_mem u
    rw [List.length_erase_of_mem u] at v
    simp only [List.length_cons]
    omega

/-- Las unidades que se unen al sitio y mediante trayectorias cubiertas
    aportan al menos un índice por cada h+1 unidades distintas. -/
theorem tamano (ha : a < N) (c : Cruce N h (X a) y)
    (l : List Nat) (d : l.Nodup)
    (cub : ∀ x, x ∈ l → En N h x ∧ Hasta N h x y) :
    l.length ≤ (h+1) * (indices N h a).length := by
  rw [← longitud]
  apply cuenta d
  intro x hx
  obtain ⟨⟨b,hb,i,hi,e⟩,p⟩ := cub x hx
  have ax : Cruce N h (X b) x :=
    ⟨i,0,(inicial hb (h:=h) (i:=i) (by omega)).trans e⟩
  obtain ⟨s,t,f⟩ := ax.trans p.cruce
  have j : Juntos N h a b :=
    (Corte.exacta ha hb).mpr (c.trans ⟨t,s,f.symm⟩)
  exact List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr
    ⟨List.mem_range.mpr hb,decide_eq_true j⟩,
      List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),e⟩⟩

#print axioms primera
#print axioms candidato_llega
#print axioms etiqueta
#print axioms pendiente
#print axioms tamano
end
end Fragmentos
