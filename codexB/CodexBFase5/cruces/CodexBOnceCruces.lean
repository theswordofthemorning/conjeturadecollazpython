import CodexBListasDeCincoNiveles

/- Codex B · La expansión del brazo de T y la contracción entre
   compañeros ponen un límite común al número de cruces en alto. -/
namespace CodexBOnceCruces
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBNudoDeV (cuatro)
open CodexBUltimoBrazo (V)
open CodexBEncuentroDieciseis (en)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBCadenasDeVeintisiete (pasa llega PadreW)
set_option maxRecDepth 62000
set_option maxHeartbeats 120000000
set_option Elab.async false
variable {x y z i : ℕ} {L : List PadreW}

def caso (y : ℕ) := decide (peso 27 y=18 → iterar 27 y%12=10 →
    10000*iterar 27 y<28893*y)

theorem pequenas : QuinceMenos.pendientes.all caso=true := by decide +kernel
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxRecDepth 5000

theorem techo (p : Cruce y x) : 10000*(3*x+1)<28893*y := by
  by_cases f : y<589824
  · have m := p.mayor
    rw [CodexBEncuentroDieciseis.viajero,Nat.mod_eq_of_lt f] at m
    have t := List.all_eq_true.mp pequenas _ m
    rw [caso,decide_eq_true_eq,p.vertice,V] at t
    exact t p.impares (by have := cuatro (en p.menor);omega)
  have t := RelojPar.altos 27 y
  rw [p.impares,p.vertice,V] at t
  omega

theorem dos (p : Cruce y x) : peso 2 y=2 ∧ 4*iterar 2 y=9*y+5 := by
  have f := cuatro (en p.mayor)
  have u : T y%2=1 := by rw [T,ite_eq_right (by omega)];omega
  have v : y%2=1 := by omega
  have q : 2*T y=3*y+1 := by rw [T,ite_eq_right (by omega)];omega
  have z : 2*T (T y)=3*T y+1 := by rw [T,ite_eq_right (by omega)];omega
  simp only [peso,iterar,v,u,true_and]
  omega

theorem suelo (p : Cruce y x) : 129140163*y<134217728*x := by
  obtain ⟨v,w⟩ := dos p
  have h := p.impares
  have e := p.vertice
  rw [show 27=2+25 by rfl,Cota.sumaPeso,v] at h
  rw [show 27=2+25 by rfl,sumar,V] at e
  have b := BasesPadres.cota 25 (iterar 2 y)
  rw [e,show peso 25 (iterar 2 y)=16 by omega] at b
  omega

theorem margen (p : Cruce y x) : 2*T x=3*x+1 ∧ 10000*x<9631*y := by
  have := cuatro (en p.menor)
  have := techo p
  rw [T,ite_eq_right (by omega)]
  omega

theorem cota (p : pasa L y x) :
    10000^L.length*x≤9631^L.length*y ∧
    (0<L.length → 10000^L.length*(2*T x)<9631^L.length*(3*y)) := by
  induction L generalizing y with
  | nil => rw [pasa] at p;simp [p]
  | cons r L ih =>
    obtain ⟨z,_,a,f⟩ := p
    obtain ⟨h,b⟩ := ih f
    obtain ⟨t,m⟩ := margen a
    rw [List.length_cons,pow_succ',pow_succ',mul_assoc,mul_assoc]
    constructor
    · apply (Nat.mul_le_mul_left _ h).trans
      rw [mul_left_comm,mul_left_comm 9631]
      exact Nat.mul_le_mul_left _ m.le
    intro _
    by_cases g : L.length=0
    · obtain rfl := List.eq_nil_of_length_eq_zero g
      rw [pasa] at f
      subst z
      simp only [List.length_nil,pow_zero,mul_one]
      exact
        (show 10000*(2*T x)<9631*(3*y) by have := techo a;omega)
    rw [mul_assoc,mul_assoc]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (b (by omega)) (by decide : 0<10000))
    rw [mul_left_comm,mul_left_comm 9631]
    exact Nat.mul_le_mul_left _ (by omega)

theorem once (p : pasa L y x) (n : L.length=11) : iterar 298 y<y := by
  have f := (cota p).2 (by omega)
  have e := llega p
  rw [n] at f e
  rw [show 298=27*11+1 by rfl,e]
  omega

end CodexBOnceCruces
#print axioms CodexBOnceCruces.techo
#print axioms CodexBOnceCruces.suelo
#print axioms CodexBOnceCruces.cota
#print axioms CodexBOnceCruces.once
