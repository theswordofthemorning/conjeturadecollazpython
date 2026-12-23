import CodexBEspectroV

/- Codex B · En todo récord alto de un mismo origen, muchas cimas
   que se pierden al copiar estaban tan cerca de la altura final
   como se quiera en términos relativos. -/
namespace CodexBBordeV
open Salidas Reinicios CodexBArbolCima CodexBPrimerExceso CodexBEntrada
open CodexBCapasV CodexBEspectroV CodexBIntervalosV CodexBConstanteClase
open CodexBPerdidasV CodexBPiesPerdidos Filter
variable {b x y i : ℕ} {u : ℝ}

theorem efectivas (a : 0<x) : (alturas x).NeBot ↔ ¬Repite x := by
  rw [alturas,←frequently_iff_neBot,frequently_atTop]
  constructor
  · intro r
    rw [fuga]
    have s (i j : ℕ) (l : i<j) (e : iterar i x=iterar j x) : False := by
      obtain ⟨b,h,z⟩ := r (2^j*x)
      obtain ⟨k,w⟩ := hasta z
      have l' : j<k := by
        by_contra! g
        have v := (CodexBReservaCaja.cota x k).trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
          (by decide) g)).trans h)
        exact v.not_gt (by rw [w.1];omega)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l'.le
      have v := w.2 (i+d) (by omega)
      rw [sumar,e,←sumar,w.1] at v
      omega
    intro i j h
    exact le_antisymm (le_of_not_gt (fun l=>s j i l h.symm)) (le_of_not_gt (fun l=>s i j l h))
  intro f B
  obtain ⟨b,l,w⟩ := altas a f B
  exact ⟨b,l,zona (conserva a w)⟩

theorem falta (e : Llega b i y) (g : 1< inverso y i) : Falta b y := by
  rw [inverso,lt_div_iff₀ (by positivity),one_mul] at g
  exact ⟨i,e,fuera ⟨e,by exact_mod_cast g⟩⟩

theorem cerca (z : Zona b x) (m : y%6=2) (e : Llega b i y)
    (l : u*factor x< inverso y i) : u*((b:ℝ)+1)<y := by
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans (limites (pos z)).1.le)
  rw [←mul_assoc,mul_comm (factor x)]
  exact (mul_lt_mul_of_pos_right l (by positivity)).trans_le
    (CodexBEspectroV.superior z (by omega) e)

theorem borde (a : 0<x) (l : u<1) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 →
      ∃ i w, ∃ S : Finset ℕ, 4^h≤S.card ∧ ∀ y∈S, y%6=2 ∧ Llega b i y ∧ peso i y=w ∧
        Falta b y ∧ u*((b:ℝ)+1)<y := by
  have p := (limites a).1
  have f := max_lt p (mul_lt_of_lt_one_left (zero_lt_one.trans p) l)
  obtain ⟨A,g,v⟩ := llena a (zero_le_one.trans (le_max_left _ _)) f le_rfl
  refine ⟨A,g,?_⟩
  intro b h z k
  obtain ⟨i,w,S,t,r⟩ := v b h z k
  refine ⟨i,w,S,t,?_⟩
  intro y q
  obtain ⟨m,e,c,s,_⟩ := r _ q
  exact ⟨m,e,c,falta e ((le_max_left _ _).trans_lt s),cerca z m e ((le_max_right _ _).trans_lt s)⟩

end CodexBBordeV

#print axioms CodexBBordeV.efectivas
#print axioms CodexBBordeV.borde

