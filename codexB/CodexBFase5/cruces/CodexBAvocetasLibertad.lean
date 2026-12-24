import CodexBAvocetasColumnas

/- Codex B · R637 · Avocetas. Una sola paridad constante en todas las continuaciones obliga a la última pregunta a ser constante en todos los positivos. -/
namespace CodexBAvocetasLibertad
open CodexBAvocetasDiferencias CodexBAvocetasEliminacion CodexBAvocetasColumnas
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)
open CodexBTodasLasClasesEnCadaLinea (color linea)

variable {F : Tabla} {m n s r k x : ℕ}

theorem impide (h : Invariantes F) (v : Distingue (F n)) (p : 0<m) :
    ¬Binaria n m F := by
  intro b
  obtain ⟨s,u,r,t,a⟩ := CodexBAvocetasVentana.periodos p (escalas h b)
  obtain ⟨x,q,y,o,d⟩ := v
  obtain ⟨H,j⟩ := CodexBLosDosExtremosDeLaDireccion.coinciden q o (by decide : 0<3) t u 1 0
  obtain ⟨k,e,l⟩ := a H
  obtain ⟨i,z,f,g,v,w,c⟩ := j k e 0
  have eq : F n (3*i+1) = F n (3*z+1) := by
    have b : Periodo (fun i=>unidades F n i=true) (2^k*r) (2^k*(r+1)) s := by
      intro j b a
      exact Bool.eq_iff_iff.mp (l j ⟨b,by omega⟩ ⟨by omega,a⟩).symm
    exact Bool.eq_iff_iff.mpr (junta b f.1 f.2 g.1 g.2 (v.trans w.symm))
  obtain ⟨l1,l2⟩ := c 0 le_rfl
  unfold color linea at l1 l2
  rw [add_zero,add_comm 1] at l1 l2
  exact d ((h n l1).trans (eq.trans (h n l2).symm))

def cambia (b : Bool) (F : Tabla) : Tabla :=
  fun j i => if j=0 then F 0 i ^^ b else F j i

theorem salto (b : Bool) (F : Tabla) (n m i : ℕ) :
    lee n (cambia b F) m i = (lee n F m i ^^ b) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [paso,paso,show sigue (cambia b F)=sigue F from by funext j t; simp [sigue,cambia]]
    change ((F 0 i ^^ b) ^^ _) = _
    rw [Bool.xor_assoc,Bool.xor_comm b,←Bool.xor_assoc]

theorem invariantes (h : Invariantes F) (b : Bool) : Invariantes (cambia b F) := by
  intro j x y g
  by_cases t : j=0
  · subst j
    change (F 0 x ^^ b)=(F 0 y ^^ b)
    rw [h 0 g]
  simpa only [cambia,ite_eq_right t] using h j g

theorem distinto (v : Distingue (F n)) (b : Bool) : Distingue (cambia b F n) := by
  obtain ⟨x,p,y,q,d⟩ := v
  refine ⟨x,p,y,q,fun g=>d ?_⟩
  by_cases t : n=0
  · subst n
    exact Bool.xor_left_inj.mp (show (F 0 x ^^ b)=(F 0 y ^^ b) from g)
  simpa only [cambia,ite_eq_right t] using g

theorem ternaria (h : Invariantes F) (v : Distingue (F n)) (p : 0<m) (b : Bool) :
    ∃ w y : ℕ, y%3≠0 ∧ y<3^w ∧ lee n F (3^w*m) y=b := by
  by_contra! a
  apply impide (invariantes h (!b)) (distinto v (!b)) p
  apply (conversion (invariantes h (!b))).mpr
  intro w y u l
  rw [salto,nula_iff]
  have g := a w y u l
  cases b <;> simp_all only [Bool.not_true,Bool.not_false,Bool.not_eq_true,Bool.not_eq_false]

theorem alto (h : Invariantes F) (v : Distingue (F n)) (p : 0<m) (b : Bool) (W : ℕ) :
    ∃ w≥W, ∃ y : ℕ, y%3≠0 ∧ y<3^w ∧ lee n F (3^w*m) y=b := by
  obtain ⟨w,y,u,q,t⟩ := ternaria h v (by positivity : 0<3^W*m) b
  refine ⟨w+W,by omega,y,u,q.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rwa [pow_add,mul_assoc]

end CodexBAvocetasLibertad
#print axioms CodexBAvocetasLibertad.impide
#print axioms CodexBAvocetasLibertad.salto
#print axioms CodexBAvocetasLibertad.invariantes
#print axioms CodexBAvocetasLibertad.distinto
#print axioms CodexBAvocetasLibertad.ternaria
#print axioms CodexBAvocetasLibertad.alto
