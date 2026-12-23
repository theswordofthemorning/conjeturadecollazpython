import CodexBRutaAbierta

/- Codex B · La primera vez que el reloj inverso alcanza cinco
   unidades, sólo puede marcar cinco o seis. En ese momento la
   ganancia ya supera el margen de la bifurcación. -/
namespace CodexBSufijoDeCinco
open CodexBTextoDeUves CodexBRutaAbierta CodexBCincoUnidades
variable {x y z w n m a b : ℕ} {d : Pieza}

theorem orden (h : enlace d x y) : x<y := by
  have g := ganancia h
  cases d <;> rw [paso] at g <;> omega

theorem sube (p : Ruta x y n) : x≤y ∧ (0<n → x<y) := by
  obtain ⟨L,l,rfl,h⟩ := p
  clear l
  induction L generalizing x with
  | nil => rw [lee] at h;rw [h,largo];omega
  | cons d L ih =>
    rw [lee] at h
    obtain ⟨z,a,b⟩ := h
    have c := (orden a).trans_le (ih b).1
    exact ⟨c.le,fun _=>c⟩

theorem escala (p : Ruta x y n) : 19683^n*(x+1)≤16384^n*(y+1) := by
  obtain ⟨L,l,rfl,h⟩ := p
  clear l
  induction L generalizing x with
  | nil => rw [lee] at h;rw [h,largo,pow_zero,pow_zero]
  | cons d L ih =>
    rw [lee] at h
    obtain ⟨z,a,b⟩ := h
    rw [largo,pow_add,pow_add]
    calc
      _ = 19683^largo L*(19683^paso d*(x+1)) := by ring
      _ ≤ 19683^largo L*(16384^paso d*(z+1)) := Nat.mul_le_mul_left _ (ganancia a).le
      _ = 16384^paso d*(19683^largo L*(z+1)) := by ring
      _ ≤ 16384^paso d*(16384^largo L*(y+1)) := Nat.mul_le_mul_left _ (ih b)
      _ = _ := by ring

theorem suficiencia (p : Ruta x y n) (h : 5≤n) (e : cerca y w) : x<w := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  have a := escala p
  rw [pow_add,pow_add,mul_comm (19683^5),mul_comm (16384^5),mul_assoc,mul_assoc] at a
  have u := (Nat.mul_le_mul_right (19683^5*(x+1))
    (Nat.pow_le_pow_left (by decide : 16384≤19683) i)).trans a
  have t := Nat.le_of_mul_le_mul_left u (by positivity : 0<16384^i)
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left (t.trans_lt e))

theorem sufijo (p : Ruta x y n) (h : 5≤n) :
    ∃ z a b, Ruta x z a ∧ Ruta z y b ∧ 5≤b ∧ b≤6 ∧ n=a+b := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases e : n≤6
    · exact ⟨x,0,n,quieta _,p,h,e,by omega⟩
    rcases primera p with l|⟨d,z,k,_,a,b,u⟩
    · omega
    have v := ancho d
    obtain ⟨w,i,j,c,f,g,m,r⟩ := ih k (by omega) b (by omega)
    exact ⟨w,_,_,une (una a) c,f,g,m,by omega⟩

end CodexBSufijoDeCinco
#print axioms CodexBSufijoDeCinco.sube
#print axioms CodexBSufijoDeCinco.escala
#print axioms CodexBSufijoDeCinco.suficiencia
#print axioms CodexBSufijoDeCinco.sufijo
