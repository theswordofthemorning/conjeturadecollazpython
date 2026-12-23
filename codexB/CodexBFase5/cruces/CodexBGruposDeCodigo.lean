import CodexBCuandoCierranCuatroCifras

/- Codex B · R254. Una marca para cada b enlaces puede
   depender del entero completo. Se permiten además a enlaces
   de margen previo y una ventana de d marcas. Basta que F
   admita todos los dibujos finitos en tramos arbitrarios. -/
namespace CodexBGruposDeCodigo
open Finset
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee de_sitio)
open CodexBOchoFilas (U)
open CodexBUltimoTipoSuficiente (Filas inicial)
open CodexBPalabrasDeCincoLetras (mantiene)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
set_option maxHeartbeats 1650000
open Classical

abbrev Regla (b : ℕ) := ℕ → Fin (4^b)
variable {a b d n w x y k : ℕ} {e : Regla b} {F : ℕ → Prop}

noncomputable def cod (e : Regla b) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (e x).val+4^b*cod e (U^[b] x) m

def Densa (F : ℕ → Prop) :=
  ∀ ⦃w : ℕ⦄, Sitio w → ∀ n N, ∃ x, Sitio x ∧ Filas w x n ∧ ∀ i≤N, F (U^[i] x)

theorem todos : Densa (fun _=>True) :=
  fun w p _ _=>⟨w,p,⟨fun _ _=>rfl,rfl⟩,fun _ _=>trivial⟩

def Descifra (F : ℕ → Prop) (e : Regla b) (a d : ℕ) :=
  ∀ ⦃x y : ℕ⦄, Sitio x → Sitio y → F x → F y → cod e x d=cod e y d →
    ∀ i<b, lee (U^[i] (U^[a] x))=lee (U^[i] (U^[a] y))

theorem cota (e : Regla b) (x n : ℕ) : cod e x n<(4^b)^n := by
  induction n generalizing x with
  | zero => rw [cod,pow_zero];decide
  | succ n ih =>
    have l := Nat.mul_le_mul_left (4^b) (show cod e (U^[b] x) n+1≤(4^b)^n from ih _)
    rw [mul_add,mul_one] at l
    have h := (e x).isLt
    rw [cod,pow_succ'];omega

theorem prefijo (e : Regla b) (x d n : ℕ) : cod e x (d+n)%(4^b)^d=cod e x d := by
  induction d generalizing x with
  | zero => rw [pow_zero,Nat.mod_one,cod]
  | succ d ih =>
    have h : cod e (U^[b] x) (d+n) ≡ cod e (U^[b] x) d [MOD (4^b)^d] := by
      unfold Nat.ModEq
      rw [ih,Nat.mod_eq_of_lt (cota _ _ _)]
    have t : cod e x (d+1+n) ≡ cod e x (d+1) [MOD (4^b)^(d+1)] := by
      rw [show d+1+n=d+n+1 by omega,cod,cod,pow_succ']
      exact (h.mul_left' _).add_left _
    exact (show _=_ from t).trans (Nat.mod_eq_of_lt (cota _ _ _))

theorem anteriores (p : Sitio w) (a n : ℕ) : ∃ x, Sitio x ∧ Filas w (U^[a] x) n := by
  induction a with
  | zero => exact ⟨w,p,fun _ _=>rfl,rfl⟩
  | succ a ih =>
    obtain ⟨y,q,g⟩ := ih
    obtain ⟨f,u,_⟩ := CodexBCincoLetras.cuatro (lee y) 0 (by decide)
    obtain ⟨x,r,_,_,t⟩ := CodexBAlfabetoCompleto.pega q u (n+a)
    have v : Filas (U^[a] y) (U^[a+1] x) n := by
      rw [Function.iterate_succ_apply]
      refine ⟨fun i l=>?_,?_⟩
      · rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
        exact t _ (by omega)
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
        ←de_sitio (mantiene q _),←de_sitio (mantiene (CodexBRetornoDeLetras.sitio r) _),t _ le_rfl]
    exact ⟨x,r,fun i l=>(g.1 i l).trans (v.1 i l),g.2.trans v.2⟩

noncomputable def grupo (F : ℕ → Prop) (e : Regla b) (a d w n : ℕ) : Finset ℕ :=
  (range ((4^b)^(d+n))).filter fun k=>∃ x, Sitio x ∧ (∀ i≤b*n, F (U^[i] x)) ∧ Filas w (U^[a] x) (b*n) ∧ cod e x (d+n)=k

theorem mem : k ∈ grupo F e a d w n ↔
    ∃ x, Sitio x ∧ (∀ i≤b*n, F (U^[i] x)) ∧ Filas w (U^[a] x) (b*n) ∧ cod e x (d+n)=k := by
  rw [grupo,mem_filter]
  refine ⟨And.right,fun h=>⟨?_,h⟩⟩
  obtain ⟨x,_,_,_,rfl⟩ := h
  exact mem_range.mpr (cota _ _ _)

theorem positivo (c : Densa F) (e : Regla b) (a d n : ℕ) (p : Sitio w) : 0<(grupo F e a d w n).card := by
  obtain ⟨x,q,h⟩ := anteriores p a (b*n)
  obtain ⟨y,r,g,t⟩ := c q (b*n+a) (b*n)
  have v : Filas w (U^[a] y) (b*n) := by
    refine ⟨fun i l=>(h.1 _ l).trans ?_,h.2.trans ?_⟩
    · rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
      exact g.1 _ (by omega)
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
    exact g.2
  exact Finset.Nonempty.card_pos ⟨_,mem.mpr ⟨y,r,t,v,rfl⟩⟩

def Menor (F : ℕ → Prop) (e : Regla b) (a d m : ℕ) :=
  ∀ ⦃w : ℕ⦄, Sitio w → ∀ n, m≤(grupo F e a d w n).card

theorem minimo (c : Densa F) (e : Regla b) (a d : ℕ) :
    ∃ m w n, 0<m ∧ Menor F e a d m ∧ Sitio w ∧ (grupo F e a d w n).card=m := by
  have h : ∃ m, ∃ w n, Sitio w ∧ (grupo F e a d w n).card=m :=
    ⟨_,2,0,Or.inl rfl,rfl⟩
  obtain ⟨x,j,p,t⟩ := Nat.find_spec h
  exact ⟨_,x,j,t ▸ positivo c e a d j p,fun y q r=>Nat.find_min' h ⟨y,r,q,rfl⟩,p,t⟩

def signo (x : ℕ) : ℤ := if x%9=2 then 2 else -3
noncomputable def valor (F : ℕ → Prop) (e : Regla b) (a d k : ℕ) : ℤ :=
  if ∃ z, Sitio z ∧ F z ∧ U^[a] z%9=2 ∧ cod e z d=k%(4^b)^d then 2 else -3

theorem recupera (l : 0<b) (r : Descifra F e a d) (p : Sitio w) (t : k∈grupo F e a d w n) :
    valor F e a d k=signo w := by
  obtain ⟨x,q,H,h,rfl⟩ := mem.mp t
  have u := inicial p (mantiene q a) h
  rw [valor,signo,prefijo]
  split
  next g =>
    obtain ⟨z,v,W,s,f⟩ := g
    have j : lee (U^[a] z)=lee (U^[a] x) := r v q W (H 0 (Nat.zero_le _)) f 0 l
    have c : w%9=2 := by rw [u,←de_sitio (mantiene q _),←j,de_sitio (mantiene v _),s]
    exact (ite_eq_left c).symm
  next g =>
    exact (ite_eq_right (fun b=>g ⟨x,q,H 0 (Nat.zero_le _),u.symm.trans b,rfl⟩)).symm

end CodexBGruposDeCodigo
#print axioms CodexBGruposDeCodigo.prefijo
#print axioms CodexBGruposDeCodigo.anteriores
#print axioms CodexBGruposDeCodigo.mem
#print axioms CodexBGruposDeCodigo.positivo
#print axioms CodexBGruposDeCodigo.minimo
#print axioms CodexBGruposDeCodigo.recupera

