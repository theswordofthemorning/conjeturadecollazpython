import CodexBLectorDeTresPosiciones

/- Codex B · R240. El lector se alimenta con los dos relojes
   reales de un viaje desde un mínimo que evita el 1. Una
   diferencia positiva de saldo en menos de 1636 enlaces
   da pendiente estrictamente mayor que uno. -/
namespace CodexBSaldoDeLosPrefijos
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra Fila lee fila tipo tabla)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (Dibujo tiempo cuenta mantiene suma avanza cotas)
open CodexBInduccionEnCincoLetras (peso)
open CodexBMismoDibujoMasArriba (Minimo)
open CodexBVueltaRealEnCadaNivel (Expande)
open CodexBLectorDeTresPosiciones (paga clave)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y i d b s t : ℕ}
set_option maxHeartbeats 1800000

noncomputable def saldo (x i : ℕ) := 2593*cuenta x i-1636*tiempo x i
noncomputable def letra (x i : ℕ) := lee (U^[i] x)
noncomputable def marca (x b i : ℕ) :=
  clave b (letra x i) (letra x (i+1)) (letra x (i+2))

structure Desde (x : ℕ) : Prop where
  sitio : Sitio x
  evita : ¬Identicos x 1
  menor : Minimo x

theorem exacta (p : Desde x) (i : ℕ) :
    1636*tiempo x i+saldo x i=2593*cuenta x i := by
  have t := CodexBDosDibujosDeAscenso.balanza p.sitio p.evita
    (k:=0) (n:= i) (by rw [pow_zero,one_mul];exact p.menor i)
  rw [saldo,Nat.add_sub_of_le (by omega)]

theorem peso_total (x i d : ℕ) : cuenta x (i+d)=cuenta x i+cuenta (U^[i] x) d := by
  rw [cuenta,suma,Cota.sumaPeso,avanza];rfl

theorem dinero (p : Desde x) (i d : ℕ) :
    saldo x i+2593*cuenta (U^[i] x) d=saldo x (i+d)+1636*tiempo (U^[i] x) d := by
  have h := exacta p (i+d)
  rw [suma,peso_total] at h
  have := exacta p i
  omega

theorem mayor (p : Desde x) (l : 0<d) (k : d<1636)
    (e : saldo x i<saldo x (i+d)) : Expande (U^[i] x) d := by
  have := dinero p i d
  exact CodexBPendienteDeLosSitios.expande (l.trans_le (cotas _ _).1) (by omega)
    ((peso (mantiene p.sitio i) d).trans_lt k)

theorem actualiza (f : Fila) (a u : Letra)
    (g : (tabla f).letra=a) (v : (tabla f).fin=tipo u)
    (e : s+2593*(tabla f).unos=t+1636*(tabla f).pasos) :
    paga s a u=some t := by
  subst a
  cases f <;> simp [tabla] at v e ⊢ <;> simp [paga,←v] <;> omega

theorem paso (p : Desde x) (i : ℕ) :
    paga (saldo x i) (letra x i) (letra x (i+1))=some (saldo x (i+1)) := by
  have q := mantiene p.sitio i
  have t := dinero p i 1
  have u := CodexBRetornoDeLetras.datos q
  have v : cuenta (U^[i] x) 1 = impares (U^[i] x) := by
    simpa only [cuenta,tiempo,add_zero] using
      (CodexBRetornoDeLetras.concreta_de q).2.2.2
  rw [v,tiempo,tiempo,add_zero] at t
  rw [letra,letra,Function.iterate_succ_apply']
  exact actualiza _ _ _ u.1 u.2 t

theorem cero (x : ℕ) : saldo x 0=0 := by simp [saldo,cuenta,tiempo,Reinicios.peso]

end CodexBSaldoDeLosPrefijos
#print axioms CodexBSaldoDeLosPrefijos.exacta
#print axioms CodexBSaldoDeLosPrefijos.dinero
#print axioms CodexBSaldoDeLosPrefijos.mayor
#print axioms CodexBSaldoDeLosPrefijos.paso
#print axioms CodexBSaldoDeLosPrefijos.cero

