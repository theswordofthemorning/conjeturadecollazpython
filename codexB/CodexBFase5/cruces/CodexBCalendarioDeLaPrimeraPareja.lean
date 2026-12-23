import CodexBRamificacionDeUnaFecha

/- Codex B · R281. Clasificación exacta por subfamilias.
   Si la primera pareja cubre todos los bits fijados, cada
   nueva fecha se obtiene fijando sólo un bit más. -/
namespace CodexBCalendarioDeLaPrimeraPareja
open Salidas (iterar)
open CodexBPrimerasPosicionesDeUnTexto (cuenta)
open CodexBElRelojDeLasParidades (bits valor paridad valoracion)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaRupturaParaMuchosAnchos (Rompe tramo directo)
open CodexBUnaSolaParejaAdelanta (Primera par regla hasta)
open CodexBUnBitDecideLaPareja (Coincide copia separa)
open CodexBRamificacionDeUnaFecha (X Sale conserva una otra)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x q i j n L k t : ℕ}
set_option maxHeartbeats 1400000

theorem cuenta_una (a : Primera x k i j) (n : ℕ) :
    cuenta (bits x) k n≤k ↔ Coincide x i j n := by
  by_cases e : iterar i x = iterar j x
  · unfold Coincide
    rw [CodexBCuentaExactaDeVentanas.completa le_rfl,Nat.add_sub_cancel]
    exact ⟨fun _=>by rw [e],fun g=>.inr ⟨i,j,a.1,a.2.1,paridad.mpr g⟩⟩
  obtain ⟨l,v⟩ := par a e
  rw [tramo v a.2.1 (by omega) n,Coincide,valoracion (hasta a e) a.1 le_rfl]
  omega

theorem exacta (a : Primera x k i j) (b : k≤n) :
    Rompe (bits x) k (n+1) ↔ Sale x i j n := by
  constructor
  · intro h
    exact ⟨(cuenta_una a _).mp ((h n).mpr (by omega)),
      fun g=>Nat.lt_irrefl _ ((h _).mp ((cuenta_una a _).mpr g))⟩
  exact fun g=>tramo (regla a b g.1 g.2) a.2.1 (by omega)

theorem pronta (p : Separa x k) (l : k+k≤L) (q t : ℕ) :
    Rompe (bits (X x L q t)) k k :=
  directo (CodexBPrimerAnchoSinRepetidos.restos.mp (separa (conserva _ _ _ _) p l))

theorem fija (a : Primera x k i j) (b : k≤n) (l : j+n<L) (g : Sale x i j n) (q t : ℕ) :
    Rompe (bits (X x L q t)) k (n+1) := by
  have f := conserva x L q t
  exact (exacta (CodexBUnBitDecideLaPareja.conserva f a (by omega)) b).mpr
    ⟨(copia f a.1.le (by omega)).mp g.1,fun h=>g.2 ((copia f a.1.le (by omega)).mpr h)⟩

theorem espera (a : Primera x k i j) (b : k≤n) (c : Nat.Coprime 2 q)
    (l : L=j+n) (g : Coincide x i j n) (d : ℕ) :
    ∃ u<2^d, ∀ t, cuenta (bits (X x L q t)) k (n+d)≤k ↔ t%2^d=u := by
  obtain ⟨u,p,v⟩ := una a.1 c l g d
  refine ⟨u,p,fun t=>?_⟩
  have e := CodexBUnBitDecideLaPareja.conserva (conserva x L q t) a (by omega)
  rw [cuenta_una e,v]

theorem calendario (a : Primera x k i j) (b : k≤n) (c : Nat.Coprime 2 q)
    (l : L=j+n) (g : Coincide x i j n) (d : ℕ) :
    ∃ u<2^(d+1), ∀ t, Rompe (bits (X x L q t)) k (n+d+1) ↔ t%2^(d+1)=u := by
  obtain ⟨u,p,v⟩ := otra a.1 c l g d
  refine ⟨u,p,fun t=>?_⟩
  have e := CodexBUnBitDecideLaPareja.conserva (conserva x L q t) a (by omega)
  rw [exacta e (by omega),v]

theorem destino (a : Primera x k i j) (b : k≤n) (c : Nat.Coprime 2 q) (p : 0<q)
    (l : L=j+n) (g : Coincide x i j n) (d z B N : ℕ) (r : z%3≠0) :
    ∃ t m, B<t ∧ N<m ∧ Rompe (bits (X x L q t)) k (n+d+1) ∧ iterar m (X x L q t)=z := by
  obtain ⟨u,pu,v⟩ := calendario a b c l g d
  obtain ⟨w,m,t,e,h⟩ := CodexBCualquierProgresion.alcanza
    (by positivity : 0<2^L*q*2^(d+1)) r (X x L q u) B N
  refine ⟨u+2^(d+1)*w,m,t.trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_add_left _ _)),e,(v _).mpr ?_,?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt pu
  unfold X at *
  rwa [mul_add,←add_assoc,←mul_assoc (2^L*q)]

end CodexBCalendarioDeLaPrimeraPareja
#print axioms CodexBCalendarioDeLaPrimeraPareja.cuenta_una
#print axioms CodexBCalendarioDeLaPrimeraPareja.exacta
#print axioms CodexBCalendarioDeLaPrimeraPareja.pronta
#print axioms CodexBCalendarioDeLaPrimeraPareja.fija
#print axioms CodexBCalendarioDeLaPrimeraPareja.espera
#print axioms CodexBCalendarioDeLaPrimeraPareja.calendario
#print axioms CodexBCalendarioDeLaPrimeraPareja.destino

