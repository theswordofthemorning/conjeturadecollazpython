import CodexBInventarioDePesos

/- Codex B · Un monomio por exceso de peso. Las cinco clases
   de origen tienen exactamente el mismo operador de suma. -/
namespace CodexBPesoFormal
open CodexBInventarioDePesos
open CodexBCincoCopias (Valida)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres tipo extra
variable {R : Type*} [CommSemiring R] {i j : ℕ}

def evalua (X : R) (v : List ℕ) : R :=
  match v with
  | [a,b,c,d,e,f] => (a:R)+b*X+c*X^2+d*X^3+e*X^4+f*X^5
  | _ => 0

theorem polinomio (X : R) (L : List ℕ) (h : ∀ a∈L, a≤5) :
    (L.map (fun a=>X^a)).sum=evalua X (cubetas L) := by
  induction L with
  | nil => simp [cubetas,evalua]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih (fun u e=>h u (List.mem_cons_of_mem _ e))]
    have := h a (by simp)
    interval_cases a <;> simp [cubetas,evalua] <;> ring

def grupo (X : R) (L : List ℕ) (j : ℕ) : R :=
    (((L.filter (fun r=>tipo r==j)).map extra).map (fun a=>X^a)).sum

theorem columna (X : R) (g : Valida i) (h : j∈tipos) :
    grupo X (padres i) j=evalua X (esperado j) := by
  rw [grupo,←cuenta g h,recuento]
  apply polinomio
  intro a e
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
  exact tamano r

def forma (X : R) (V : ℕ → R) :=
    (6+X)*V 0+V 1+(18+7*X+X^2)*(V 3+V 7)+
      (482+478*X+248*X^2+77*X^3+14*X^4+X^5)*V 8

theorem particion (X : R) (V : ℕ → R) (L : List ℕ) :
    (L.map (fun r=>X^extra r*V (tipo r))).sum=
      grupo X L 0*V 0+grupo X L 1*V 1+grupo X L 3*V 3+grupo X L 7*V 7+grupo X L 8*V 8 := by
  induction L with
  | nil => simp [grupo]
  | cons r L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    have e := caso r
    simp [tipos] at e
    rcases e with e|e|e|e|e <;> simp [grupo,e] <;> ring

theorem suma (X : R) (V : ℕ → R) (g : Valida i) :
    ((padres i).map (fun r=>X^extra r*V (tipo r))).sum=forma X V := by
  rw [particion,columna X g (by decide : 0∈tipos),columna X g (by decide : 1∈tipos),
    columna X g (by decide : 3∈tipos),columna X g (by decide : 7∈tipos),
    columna X g (by decide : 8∈tipos)]
  norm_num [evalua,esperado,forma];ring

def A (X : R) := 43+15*X+2*X^2
def H (X : R) := 525+493*X+250*X^2+77*X^3+14*X^4+X^5
def B (X : R) := 2496+2420*X+1244*X^2+385*X^3+70*X^4+5*X^5

theorem saldo (X : R) : B X+3*A X=5*H X := by rw [A,H,B];ring

end CodexBPesoFormal
#print axioms CodexBPesoFormal.polinomio
#print axioms CodexBPesoFormal.particion
#print axioms CodexBPesoFormal.suma
#print axioms CodexBPesoFormal.saldo
