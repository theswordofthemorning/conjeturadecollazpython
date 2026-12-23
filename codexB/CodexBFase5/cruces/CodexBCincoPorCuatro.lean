import CodexBAlfabetoCompleto

/- Codex B · R186. Índice denso de dibujos. Al último punto
   le corresponde una letra, y cada enlace hacia atrás ocupa
   exactamente un dígito en base cuatro. -/
namespace CodexBCincoPorCuatro
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo extiende mantiene)
open CodexBRetornoDeLetras (sitio pareja datos)
open CodexBAlfabetoCompleto (ultima pega)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n k : ℕ}
set_option maxHeartbeats 1450000

def cantidad (n : ℕ) := 5*4^n
noncomputable def codigo (x : ℕ) : ℕ → ℕ
  | 0 => numero (lee x)
  | n+1 => pos (lee x)+4*codigo (U x) n

theorem limites (a : Letra) : numero a<5 ∧ pos a<4 := by cases a <;> decide

theorem cota (x n : ℕ) : codigo x n<cantidad n := by
  induction n generalizing x with
  | zero => rw [codigo,cantidad,pow_zero,mul_one];exact (limites _).1
  | succ n ih =>
    have h := ih (U x)
    unfold cantidad at *
    rw [codigo,pow_succ]
    have := (limites (lee x)).2
    omega

theorem igual (h : Dibujo x y n) : codigo x n=codigo y n := by
  induction n generalizing x y with
  | zero => rw [codigo,codigo,show lee x=lee y from h 0 le_rfl]
  | succ n ih =>
    obtain ⟨a,b⟩ := extiende.mp h
    rw [codigo,codigo,a,ih b]

theorem exacto (p : Sitio x) (q : Sitio y) :
    codigo x n=codigo y n ↔ Dibujo x y n := by
  refine ⟨fun h=>?_,igual⟩
  induction n generalizing x y with
  | zero =>
    rw [codigo,codigo] at h
    have a : ∀ s t : Letra, numero s=numero t → s=t := by decide +kernel
    intro i l
    rw [show i=0 by omega]
    exact a _ _ h
  | succ n ih =>
    rw [codigo,codigo] at h
    have u := (limites (lee x)).2
    have v := (limites (lee y)).2
    have r := ih (sitio p) (sitio q) (by omega)
    have k := pareja p q (by omega) (congrArg tipo (r 0 (by omega)))
    exact extiende.mpr ⟨by rw [←(datos p).1,←(datos q).1,k],r⟩

theorem todos (h : k<cantidad n) : ∃ z, Sitio z ∧ codigo z n=k := by
  induction n generalizing k with
  | zero =>
    have t : ∀ a : Fin 5, ∃ s : Letra, numero s=a.val := by decide +kernel
    obtain ⟨s,g⟩ := t ⟨k,by simpa [cantidad] using h⟩
    exact ⟨_,(ultima s).1,by rw [codigo,(ultima s).2];exact g⟩
  | succ n ih =>
    have j : k/4<cantidad n := by
      unfold cantidad at *
      rw [pow_succ] at h
      omega
    obtain ⟨y,p,e⟩ := ih j
    obtain ⟨f,g,r⟩ := cuatro (lee y) (k%4) (by omega)
    obtain ⟨z,q,_,v,t⟩ := pega p g n
    exact ⟨z,q,by rw [codigo,v,r,←igual t,e,Nat.mod_add_div]⟩

noncomputable def indice (x n : ℕ) : Fin (cantidad n) := ⟨codigo x n,cota _ _⟩

theorem finito (p : Sitio x) (q : Sitio y) :
    indice x n = indice y n ↔ Dibujo x y n := Fin.ext_iff.trans (exacto p q)

theorem repeticion (p : Sitio x) (b N : ℕ) :
    ∃ i j, N ≤ i ∧ i<j ∧ j≤N+cantidad b ∧ Dibujo (U^[i] x) (U^[j] x) b := by
  let f (a : Fin (cantidad b+1)) := indice (U^[N+a.val] x) b
  obtain ⟨a,c,t,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have v : a.val≠c.val := fun h=>t (Fin.ext h)
  rcases lt_or_gt_of_ne v with u|u
  · exact ⟨_,_,by omega,by omega,by omega,(finito (mantiene p (N+a.val)) (mantiene p (N+c.val))).mp e⟩
  exact ⟨_,_,by omega,by omega,by omega,(finito (mantiene p (N+c.val)) (mantiene p (N+a.val))).mp e.symm⟩

end CodexBCincoPorCuatro
#print axioms CodexBCincoPorCuatro.cota
#print axioms CodexBCincoPorCuatro.exacto
#print axioms CodexBCincoPorCuatro.todos
#print axioms CodexBCincoPorCuatro.finito
#print axioms CodexBCincoPorCuatro.repeticion
