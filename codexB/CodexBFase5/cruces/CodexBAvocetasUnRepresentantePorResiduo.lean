import CodexBAvocetasSepararElCoeficienteDelResto

/- Codex B · R1089 · Avocetas. La tabla completa de igualdades de los cuatro relojes se obtiene de un módulo pequeño de M. Vale para todo M mayor o igual que tres a la t. -/
namespace CodexBAvocetasUnRepresentantePorResiduo
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasElRestoAlSumarUno (resto identidad limite)
open CodexBAvocetasLosImparesDelBorde (fila mas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasSepararElCoeficienteDelResto (factor error separa cabe codigos)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)

theorem igual (P : x<m) (Q : y<m) :
    m*a+x=m*b+y ↔ a=b ∧ x=y := by
  constructor
  · intro e
    have z := congrArg (fun v => v%m) e
    simp only [Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_eq_of_lt P,
      Nat.mod_eq_of_lt Q] at z
    subst y
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e),rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem lectura (A : a≤t) (B : b≤t) (g : 3^t≤m) (p q : ℕ) :
    iterar a (fila m p)=iterar b (fila m q) ↔
      factor t a m p=factor t b m q ∧ error t a m p=error t b m q := by
  have u : 0<m := lt_of_lt_of_le (by positivity) g
  rw [←igual (cabe A g p) (cabe B g q),←separa A u,←separa B u]
  constructor
  · intro e;rw [e]
  exact fun l=>Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) l)

theorem compara (A : a≤t) (B : b≤t) (g : 3^t≤m) (h : 3^t≤n) (l : m ≡ n [MOD 2^t]) (p q : ℕ) :
    iterar a (fila m p)=iterar b (fila m q) ↔ iterar a (fila n p)=iterar b (fila n q) := by
  have u : 0<m := lt_of_lt_of_le (by positivity) g
  have v : 0<n := lt_of_lt_of_le (by positivity) h
  rw [lectura A B g,lectura A B h,(codigos A u v l p).1,(codigos A u v l p).2,
    (codigos B u v l q).1,(codigos B u v l q).2]

theorem reuniones (g : 3^t≤m) (h : 3^t≤n) (l : m ≡ n [MOD 2^t]) (p q : ℕ) :
    Cita t (fila m p) (fila m q) ↔ Cita t (fila n p) (fila n q) := by
  constructor <;> rintro ⟨a,A,b,B,e⟩
  · exact ⟨a,A,b,B,(compara A B g h l p q).mp e⟩
  exact ⟨a,A,b,B,(compara A B g h l p q).mpr e⟩

theorem representante (g : 3^t≤m) (h : 3^t≤n) (l : m ≡ n [MOD 2^t]) :
    acierta t (fila m)=true ↔ acierta t (fila n)=true :=
  lee fun p _ q _=>reuniones g h l p q

end CodexBAvocetasUnRepresentantePorResiduo
#print axioms CodexBAvocetasUnRepresentantePorResiduo.igual
#print axioms CodexBAvocetasUnRepresentantePorResiduo.lectura
#print axioms CodexBAvocetasUnRepresentantePorResiduo.compara
#print axioms CodexBAvocetasUnRepresentantePorResiduo.reuniones
#print axioms CodexBAvocetasUnRepresentantePorResiduo.representante
