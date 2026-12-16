/- Si los dos sitios tienen representantes suficientemente bajos, un fallo
   permanente obligaría a otro fallo de la misma progresión más abajo. -/
import TresDesdeOnce
namespace FalloMenor
open Salidas Copa Banda Ramas
set_option maxHeartbeats 2000000

def Bien (k : Nat) := Junta (9*k+2) (81*k+20)
def Antes (x : Nat) := ∀ k, 9*k+2 < x → Bien k
def Admite (a b : Nat) (p : Afin) : Bool :=
  UnaClase.permite 12 3 p && p.1 ≤ 32*a && p.2 < 32*b

theorem aceptar {a b v : Nat} (h : Antes (24*(a*v+b))) :
    Acepta (Admite a b) v := by
  intro p _ e
  simp only [Admite, UnaClase.permite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  obtain ⟨⟨⟨d,r⟩,u⟩,w⟩ := e
  have div : 12 ∣ p.1*v :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero d) (Nat.dvd_mul_right _ v)
  have res : valor p v % 12 = 3 := by
    rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add,Nat.mod_mod,r]
  have le := Nat.mul_le_mul_right v u
  rw [Nat.mul_assoc] at le
  have z : 9*(valor p v / 12)+2 < 24*(a*v+b) := by unfold valor at *; omega
  have j := (IndiceOnce.Tres.trasladar (valor p v / 12)).mpr (h _ z)
  rwa [show 12*(valor p v / 12)+3=valor p v by omega] at j

def Hoja (a b : Nat) := ∀ v, 1<a*v+b → Antes (24*(a*v+b)) → Cae (a*v+b)

theorem cert {a b : Nat} (z : Afin) (qs : List Afin)
    (e : valido (Admite a b) (a,b) z qs = true)
    (p : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) : Hoja a b := by
  intro v hv h
  refine ⟨valor z v,?_,?_,encadenar (a,b) z v qs (aceptar h) e⟩
  · unfold valor
    omega
  · unfold valor
    have := Nat.mul_le_mul_right v p.2.1
    rcases p.2.2 with l|⟨l,w,k⟩
    · omega
    · have u : 0<v := Nat.pos_of_ne_zero (by intro j; rw [j,Nat.mul_zero] at hv; omega)
      have := Nat.mul_lt_mul_of_pos_right k u
      omega

theorem partir {a b : Nat} (l : Hoja (2*a) b) (u : Hoja (2*a) (b+a)) :
    Hoja a b := by
  intro v hv h
  rcases ramas_paridad a b v with e|e <;> rw [e] at hv h ⊢
  · exact l _ hv h
  · exact u _ hv h

def Tabla := ∀ b, 0<b → b≤36 → Hoja 36 b

theorem indice (c : Tabla) {x : Nat} (h : Antes x) (a : Nat)
    (ha : 0<a) (t : 24*a ≤ x) : Une a 1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases uno : a = 1
    · rw [uno]; exact identidad _
    let b := (a-1)%36+1
    have e : 36*((a-1)/36)+b=a := by unfold b; omega
    have f := c b (by unfold b; omega) (by unfold b; omega) ((a-1)/36)
    rw [e] at f
    obtain ⟨y,hy,ly,j⟩ := f (by omega) (fun k l => h k (by omega))
    exact j.encadena (ih y ly hy (by omega))

theorem base (c : Tabla) {x : Nat} (h : Antes x) (n : Nat)
    (hn : 0<n) (t : 12*(n+1) ≤ x) : Llega n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases par : n%2=0
    · apply (un_paso n).mp
      rw [paso (n/2) (Or.inl (by omega))]
      exact ih _ (by omega) (by omega) (by omega)
    have j : Junta (2*((n+1)/2)-1) 1 := indice c h ((n+1)/2) (by omega) (by omega)
    rw [show 2*((n+1)/2)-1=n by omega] at j
    exact (mismo_fin j).mpr ⟨0,rfl⟩

def Bajo (x n : Nat) := ∃ i, 0 < iterar i n ∧ 12*(iterar i n + 1) ≤ x
def Dos (k : Nat) := Bajo (9*k+2) (9*k+2) ∧ Bajo (9*k+2) (81*k+20)

theorem llega (c : Tabla) {x n : Nat} (h : Antes x) (b : Bajo x n) : Llega n := by
  obtain ⟨i,hp,t⟩ := b
  exact (avanza n i).mp (base c h _ hp t)

theorem enlace (c : Tabla) {k : Nat} (h : Antes (9*k+2)) (d : Dos k) : Bien k := by
  obtain ⟨i,a⟩ := llega c h d.1
  obtain ⟨j,b⟩ := llega c h d.2
  exact ⟨i,j,a.trans b.symm⟩

theorem menor (c : Tabla) {k : Nat} (d : Dos k) (f : ¬Bien k) :
    ∃ l, l < k ∧ ¬Bien l := by
  apply Classical.byContradiction
  intro e
  exact f (enlace c (fun l u => Classical.byContradiction (fun z => e ⟨l,by omega,z⟩)) d)

theorem cierre (c : Tabla) : UnaClase.Todas ↔ ∀ k, Bien k ∨ Dos k := by
  constructor
  · intro h k
    exact Or.inl (UnaClase.reunion h (by omega) (by omega))
  intro h
  have todas (k : Nat) : Bien k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases h k with listo|d
      · exact listo
      exact enlace c (fun l u => ih l (by omega)) d
  intro n hn
  exact base c (x:=12*(n+1)) (fun k _ => todas k) n hn (Nat.le_refl _)

#print axioms aceptar
#print axioms cert
#print axioms indice
#print axioms base
#print axioms menor
#print axioms cierre
end FalloMenor
