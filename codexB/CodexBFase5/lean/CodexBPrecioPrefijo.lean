import CodexBEntradasFijas

/- Codex B · El precio inverso de dos tramos multiplicados y el
   criterio para anteponer un prefijo. El último sitio del prefijo
   se controla por separado. Puede ser un punto de pérdida. -/
namespace CodexBPrecioPrefijo
open Salidas Reinicios CodexBEntradasFijas CodexBRecordPrecio CodexBArbolCima
open CodexBIntervalosV CodexBRecuperaV CodexBPiesPerdidos CodexBTroncoPar
open CodexBPerdidasV CodexBPodaRecord
variable {x a b i j w z y n m J K d k t : ℕ} {u v : ℝ}

theorem positivo (j w : ℕ) : 0<coste j w := by unfold coste;positivity

theorem producto (j i w k : ℕ) : coste (j+i) (w+k)=coste j w*coste i k := by
  unfold coste
  rw [pow_add,pow_add,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem orden (h : peso j x=w) (s : coste j w<coste i (peso i x)) : Mayor x i j := by
  subst w
  rw [coste,coste,div_lt_div_iff₀ (by positivity) (by positivity)] at s
  unfold Mayor
  exact_mod_cast s

theorem prefijo (a J K t : ℕ) : let x:=a+2^J*3^K*t
    iterar J x=iterar J a+3^(peso J a+K)*t ∧ ∀ i≤J, peso i x=peso i a := by
  dsimp
  rw [mul_assoc,pow_add,mul_assoc (3^_)]
  refine ⟨(alzar _ _ _).1,?_⟩
  intro i h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,mul_assoc]
  exact (alzar _ _ _).2

def Antes (a J : ℕ) (v : ℝ) := ∀ i<J, v<coste i (peso i a)

theorem pega (p : 0<x) (m : iterar J x=y) (z : peso J x=k)
    (e : Llega b j y) (w' : peso j y=w) (r : Antes x J (coste (J+j) (k+w))) :
    Llega b (J+j) x ∧ peso (J+j) x=k+w ∧ (Conserva b y → Conserva b x) ∧
      (Falta b y → Falta b x) := by
  have n : peso (J+j) x=k+w := by rw [Cota.sumaPeso,z,m,w']
  have g : iterar (J+j) x=b+1 := by rw [sumar,m,e.1]
  have f : Llega b (J+j) x := by
    refine ⟨g,?_⟩
    intro i l
    rcases lt_or_ge i J with u|u
    · have h := supera p l.le (orden n (r _ u))
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar,m]
    exact e.2 d (by omega)
  have s : Conserva b x ↔ ∀ i<J+j, Mayor x i (J+j) := by
    constructor
    · rintro ⟨i,q⟩
      obtain ⟨u,t⟩ := (entrada _ _ _).mp q
      rw [←CodexBPesoArbol.una u f]
      exact (record _ _).mp t
    exact fun u=>⟨_,(entrada _ _ _).mpr ⟨f,(record _ _).mpr u⟩⟩
  have v : Conserva b y ↔ ∀ i<j, Mayor y i j := by
    constructor
    · rintro ⟨i,q⟩
      obtain ⟨u,t⟩ := (entrada _ _ _).mp q
      rw [←CodexBPesoArbol.una u e]
      exact (record _ _).mp t
    exact fun u=>⟨_,(entrada _ _ _).mpr ⟨e,(record _ _).mpr u⟩⟩
  refine ⟨f,n,?_,?_⟩
  · rw [s,v]
    intro h i l
    rcases lt_or_ge i J with u|u
    · exact orden n (r _ u)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [CodexBRecordCercano.salta,m]
    exact h _ (by omega)
  contrapose
  rw [←alternativa (fin e),←alternativa (fin f),s,v]
  intro h i l
  have a := h (J+i) (by omega)
  rwa [CodexBRecordCercano.salta,m] at a


theorem queda (g : Conserva b y) (e : Llega b j y) (v : Entra y k d x)
    (t : coste (d+j) (k+peso j y)<1) :
    Llega b (d+j) x ∧ peso (d+j) x=k+peso j y ∧ Conserva b x := by
  have h : Antes x d (coste (d+j) (k+peso j y)) := by
    intro i l
    refine t.trans_le ?_
    rw [coste,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast v.2.2.2.2 _ l.le
  obtain ⟨f,w,s,_⟩ := pega (by have := v.1;omega) v.2.1 v.2.2.1 e rfl h
  exact ⟨f,w,s g⟩

theorem sale (e : Llega b j y) (z' : 2^d*y<3^k*(b+1)) (v : Entra y k d x)
    (t : 1<coste (d+j) (k+peso j y)) :
    Llega b (d+j) x ∧ peso (d+j) x=k+peso j y ∧ Falta b x := by
  obtain ⟨f,w⟩ := CodexBBandasV.cubre e v z'
  rw [add_comm _ k] at w
  exact ⟨f,w,CodexBBordeV.falta f (by rw [inverso,w];exact t)⟩

end CodexBPrecioPrefijo

#print axioms CodexBPrecioPrefijo.pega
#print axioms CodexBPrecioPrefijo.queda
#print axioms CodexBPrecioPrefijo.sale

