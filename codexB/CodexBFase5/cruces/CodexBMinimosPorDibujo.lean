import CodexBPendienteDeLosSitios

/- Codex B · R192. Dentro de una colección de sitios estable por U,
   el representante de cada dibujo presente es el MENOR entero con
   ese dibujo en la colección. Cada paso usa una flecha real y
   después vuelve a tomar el mínimo, si hace falta. -/
namespace CodexBMinimosPorDibujo
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo)
open CodexBCincoPorCuatro (cantidad indice finito)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {S : Set ℕ} {x y b n i j d : ℕ}
set_option maxHeartbeats 1400000
open scoped Classical

structure Cerrado (S : Set ℕ) : Prop where
  sitios : ∀ {x}, x∈S → Sitio x
  avanza : ∀ {x}, x∈S → U x∈S

def Menor (S : Set ℕ) (b x : ℕ) :=
  x∈S ∧ ∀ y∈S, indice y b = indice x b → x≤y

noncomputable def minimo (S : Set ℕ) (b x : ℕ) :=
  if h : ∃ z, z∈S ∧ indice z b = indice x b then Nat.find h else x

noncomputable def pasa (S : Set ℕ) (b x : ℕ) := minimo S b (U x)

theorem toma (p : x∈S) (b : ℕ) :
    Menor S b (minimo S b x) ∧ indice (minimo S b x) b = indice x b ∧ minimo S b x≤x := by
  have h : ∃ z, z∈S ∧ indice z b = indice x b := ⟨x,p,rfl⟩
  have t := Nat.find_spec h
  rw [minimo,dite_eq_left h]
  exact ⟨⟨t.1,fun y q e=>Nat.find_min' h ⟨q,e.trans t.2⟩⟩,t.2,Nat.find_min' h ⟨p,rfl⟩⟩

theorem unico (p : Menor S b x) (q : Menor S b y) (h : indice x b = indice y b) : x=y :=
  le_antisymm (p.2 _ q.1 h.symm) (q.2 _ p.1 h)

theorem paso (c : Cerrado S) (h : x∈S) (b : ℕ) :
    Menor S b (pasa S b x) ∧ Dibujo (U x) (pasa S b x) b ∧ pasa S b x≤U x := by
  obtain ⟨m,g,k⟩ := toma (c.avanza h) b
  exact ⟨m,(finito (c.sitios (c.avanza h)) (c.sitios m.1)).mp g.symm,k⟩

theorem cambia (c : Cerrado S) (h : x∈S) (e : pasa S b x≠U x) :
    pasa S b x+9*2^tiempo (U x) b ≤ U x := by
  obtain ⟨m,g,k⟩ := paso c h b
  have s := CodexBMismoViajeEnCincoLetras.separa (c.sitios (c.avanza h)) (c.sitios m.1) g e.symm
  rw [Nat.dist_eq_sub_of_le_right k] at s
  omega

theorem mantiene (c : Cerrado S) (p : Menor S b x) (i : ℕ) :
    Menor S b ((pasa S b)^[i] x) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (paso c ih.1 b).1

def Simple (b x d : ℕ) (f : ℕ → ℕ) :=
  ∀ i j, i<j → j<d → indice (f^[i] x) b≠indice (f^[j] x) b

theorem vuelta (c : Cerrado S) (a : S.Nonempty) (b : ℕ) :
    ∃ x d, Menor S b x ∧ 0<d ∧ d≤cantidad b ∧ (pasa S b)^[d] x=x ∧ Simple b x d (pasa S b) := by
  obtain ⟨y,p⟩ := a
  let z := minimo S b y
  let f := pasa S b
  have t (i : ℕ) : Menor S b (f^[i] z) := mantiene c (toma p b).1 i
  let r (i : Fin (cantidad b+1)) := indice (f^[i.val] z) b
  obtain ⟨i,j,k,h⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  have e := unico (t i.val) (t j.val) h
  have l : i.val≠j.val := fun u=>k (Fin.ext u)
  have g : ∃ d, 0<d ∧ d≤cantidad b ∧ ∃ x, Menor S b x ∧ f^[d] x=x := by
    rcases lt_or_gt_of_ne l with v|v
    · refine ⟨j.val-i.val,by omega,by omega,_,t i.val,?_⟩
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel v.le,e]
    refine ⟨i.val-j.val,by omega,by omega,_,t j.val,?_⟩
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel v.le,e]
  obtain ⟨d,bound,x,u,w⟩ := Nat.find_spec g
  refine ⟨x,_,u,d,bound,w,?_⟩
  intro m n l₀ l₁ same
  have s := unico (mantiene c u m) (mantiene c u n) same
  refine Nat.find_min g (m:=n-m) (by omega) ⟨by omega,by omega,_,mantiene c u m,?_⟩
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel l₀.le]
  exact s.symm

end CodexBMinimosPorDibujo
#print axioms CodexBMinimosPorDibujo.toma
#print axioms CodexBMinimosPorDibujo.paso
#print axioms CodexBMinimosPorDibujo.cambia
#print axioms CodexBMinimosPorDibujo.mantiene
#print axioms CodexBMinimosPorDibujo.vuelta
