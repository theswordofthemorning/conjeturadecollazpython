import CodexBDatosDeUnaRuta

/- Codex B · Un comienzo por llegada a duración dada. A igualdad
   de corte en los enteros puede haber más comienzos que llegadas.
   La cota de la cola sirve por separado en los dos sentidos. -/
namespace CodexBColaEnAmbosSentidos
open Finset CodexBRegistroDeUnaRuta CodexBTextoDeUves
open CodexBRutaAbierta (abre Ruta)
open CodexBPeriodicas (cuenta)
open CodexBCuentaAmbosSentidos CodexBVentanaDeRutas
open CodexBCambioDeBase (binario)
open CodexBCuentaEnUnaVuelta (conjunto pertenece)
open CodexBComponenteIlimitada (de_tiempo)
open Sentido
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n N : ℕ} {s : Sentido}

def hay : Sentido → ℕ → ℕ → Prop
  | directo => parte
  | inverso => recibe

def larga (s : Sentido) (n x : ℕ) := ∃ L y, n≤largo L ∧ recorre s L x y

theorem menos (n N : ℕ) : cuenta (recibe n) N≤cuenta (parte n) N := by
  let S := conjunto (recibe n) N
  let T := conjunto (parte n) N
  have E (z : S) : ∃ x : T, Ruta x.val z.val n := by
    obtain ⟨a,i,x,r,p,q,t⟩ := pertenece.mp z.property
    have b := de_tiempo t
    exact ⟨⟨x,pertenece.mpr ⟨by omega,i,z,r,p,q,t⟩⟩,t⟩
  choose f g using E
  have j : Function.Injective f := by
    intro z w e
    obtain ⟨L,_,u,v⟩ := g z
    obtain ⟨K,_,a,b⟩ := g w
    rw [e] at v
    exact Subtype.ext ((CodexBExtremosUnicos.o_iguales_o_disjuntas
      (u.trans a.symm) v b (.inl rfl)).2.1)
  exact card_le_card_of_injective j

theorem caben (h : ancho n≤N) (s : Sentido) :
    cuenta (hay s n) N*128^n*589824≤13600*N := by
  have a : cuenta (hay s n) N≤cuenta (parte n) N := by
    cases s
    · exact le_rfl
    exact menos n N
  let k := N/ancho n+1
  have p : 0<ancho n := by unfold ancho;positivity
  have b : N≤binario n k := by
    rw [binario,←mul_assoc]
    change N≤ancho n*k
    unfold k
    rw [Nat.mul_succ]
    have := Nat.mod_lt N p
    have := Nat.div_add_mod N (ancho n)
    omega
  have c : ancho n*k≤2*N := by
    unfold k
    rw [Nat.mul_succ]
    have := Nat.mul_div_le N (ancho n)
    omega
  have r := a.trans (CodexBMediaComun.orden _ b).1
  change _ ≤ #(conjunto (parte n) (binario n k)) at r
  rw [CodexBCuentaAmbosSentidos.salida] at r
  have t : 117^n*128^n≤2^(14*n) := by
    rw [←mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) n
  calc
    _ ≤ 6800*117^n*k*128^n*589824 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (CodexBTechoDeLaCuenta.ida n)))
    _ = 6800*(589824*(117^n*128^n)*k) := by ring
    _ ≤ 6800*(ancho n*k) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t))
    _ ≤ _ := by omega

theorem dos (h : 0<n) (p : larga s n x) : hay s n x ∨ hay s (n+1) x := by
  obtain ⟨L,y,t,v⟩ := p
  cases s with
  | directo =>
    exact CodexBUmbralDeUnaRuta.cruce
      (CodexBComponenteIlimitada.positiva (abre v) (h.trans_le t)) t
  | inverso =>
    have a := CodexBAlturaDeUnGrupo.atraviesa (abre v) (show n-1<largo L by omega)
    rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at a
    exact a

theorem cola (h : 0<n) (p : ancho (n+1)≤N) (s : Sentido) :
    cuenta (larga s n) N*128^n*43≤N := by
  have l : ancho n≤ancho (n+1) := by unfold ancho;gcongr;omega
  have v := caben (l.trans p) s
  have w := caben p s
  rw [pow_succ,←mul_assoc] at w
  have a := CodexBDiscrepancia.aproxima (P:=larga s n) (Q:=hay s n)
    (R:=hay s (n+1)) (fun _=>dos h) N
  have b := Nat.mul_le_mul_right (128^n) a
  rw [add_mul] at b
  omega

end CodexBColaEnAmbosSentidos

#print axioms CodexBColaEnAmbosSentidos.menos
#print axioms CodexBColaEnAmbosSentidos.caben
#print axioms CodexBColaEnAmbosSentidos.dos
#print axioms CodexBColaEnAmbosSentidos.cola
