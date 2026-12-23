import CodexBVertice

/- Codex B · Cada fila n ≡ 1 (mod 3) compara dos impares admisibles.
   El mayor identifica el origen y el menor conserva la etiqueta local. -/
namespace CodexBFila
open Salidas CodexBIdentidad CodexBVisita CodexBVertice
variable {n x v y z d : ℕ}

def Fila (n : ℕ) : Prop := n%3=1
def Admite (x : ℕ) : Prop := x%2=1 ∧ x%3≠2
noncomputable def izq (n : ℕ) := if n%2=1 then n else owner (impar n)
noncomputable def der (n : ℕ) := owner (2*n)
noncomputable def mayor (n : ℕ) := max (izq n) (der n)
noncomputable def menor (n : ℕ) := min (izq n) (der n)
def Empate (n : ℕ) : Prop := izq n=der n
def clave (t : ℕ) := if t%3=1 then t else 2*t

theorem fijo (z : ℕ) : owner (owner z)=owner z := by
  obtain ⟨i,e⟩ := reaches z
  have h := nonincreasing (owner z) i
  rw [e] at h
  exact le_antisymm (propio _) h

theorem no_dos (h : owner z=z) (p : 0<z) : z%3≠2 := by
  intro k
  let b := (2*z-1)/3
  have a : T b=z := by unfold b T;split <;> omega
  have c := least (v:=z) (y:=b) ⟨1,a⟩
  unfold b at c
  omega

theorem izquierda (h : Fila n) : Admite (izq n) ∧ izq n≤n := by
  unfold Fila at h
  unfold izq Admite
  split
  · omega
  · have k : EsV n := by unfold EsV;omega
    obtain ⟨i,_,_,_,_,p,s⟩ := brazos k
    have c := propio (impar n)
    refine ⟨⟨?_,no_dos (fijo _) (positive p)⟩,by omega⟩
    rcases lt_or_eq_of_le c with m|m
    · exact impar_menor _ m
    omega

theorem derecha (h : Fila n) : Admite (der n) ∧ 3*der n+1≤4*n := by
  have j : EsV (4*n) := by unfold Fila at h;unfold EsV;omega
  obtain ⟨_,e,p,_,_,_,s⟩ := brazos j
  rw [show 4*n/2=2*n by omega] at p
  have l := least (v:=2*n) (y:=impar (4*n)) ⟨1,p⟩
  unfold der
  exact ⟨⟨impar_menor _ (by omega),no_dos (fijo _) (positive (by omega))⟩,by omega⟩

theorem cotas (h : Fila n) : Admite (mayor n) ∧ Admite (menor n) ∧
    3*mayor n+1≤4*n ∧ menor n≤n := by
  have a := izquierda h
  have b := derecha h
  unfold mayor menor Admite at *
  omega

theorem par (h : Fila n) (e : n%2=0) :
    EsV n ∧ izq n=owner (impar n) ∧ owner n=min n (der n) ∧
    menor n=owner (n/2) ∧ izq n<n := by
  have v : EsV n := by unfold Fila at h;unfold EsV;omega
  have a : izq n=owner (impar n) := by simp [izq,e]
  have b : owner n=min n (der n) := directo h
  have g := propio (impar n)
  have c := (brazos v).2.2.2.2.2.2
  refine ⟨v,a,b,?_,by omega⟩
  rw [minimo v]
  unfold bajo menor
  rw [a,b]
  omega

theorem impar_fila (h : Fila n) (e : n%2=1) :
    izq n=n ∧ menor n=owner n := by
  have a : izq n=n := by simp [izq,e]
  exact ⟨a,by rw [menor,a];exact (directo h).symm⟩

theorem baja_directa (h : Fila n) (j : n<der n) :
    ∃ d, Primera (der n) (d+1) ∧ clave (iterar (d+1) (der n))=n := by
  have k : T (2*n)=n := by simp [T]
  have g : owner (T (2*n))<owner (2*n) := by rw [k]; exact (propio n).trans_lt j
  have p : 0<2*n := by unfold Fila at h;omega
  obtain ⟨d,u,a⟩ := arista p g
  refine ⟨d,a,?_⟩
  unfold der
  rw [CodexBVisita.paso,u,k,clave,ite_eq_left (show n%3=1 from h)]

theorem baja_v (h : Fila n) (e : n%2=0) (p : x%2=1) :
    (∃ d, Primera x (d+1) ∧ n=2*iterar (d+1) x) ↔
    (¬Empate n ∧ x=mayor n ∧ der n<n) := by
  obtain ⟨v,a,b,_,l⟩ := par h e
  rw [alto_iff v p]
  have r := (derecha h).1.1
  unfold alto bajo Empate mayor
  rw [←a,b]
  omega

theorem baja (h : Fila n) : (¬Empate n ∧ x=mayor n) ↔
    Admite x ∧ ∃ d, Primera x d ∧ clave (iterar d x)=n := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(cotas h).1,?_⟩
    have g := (izquierda h).2
    have j := (derecha h).1.1
    rcases lt_trichotomy n (der n) with b|b|b
    · rw [show mayor n=der n by unfold mayor;omega]
      obtain ⟨d,q,r⟩ := baja_directa h b
      exact ⟨d+1,q,r⟩
    · have k := (impar_fila h (by omega)).1
      exact False.elim (a (by unfold Empate;omega))
    · rcases Nat.mod_two_eq_zero_or_one n with e|e
      · obtain ⟨d,q,r⟩ := (baja_v (x:=mayor n) h e (cotas h).1.1).mpr ⟨a,rfl,b⟩
        refine ⟨d+1,q,?_⟩
        unfold Fila at h
        unfold clave
        split <;> omega
      · obtain ⟨w,c⟩ := impar_fila h e
        have l : owner n<n := by rw [←c,menor];omega
        rw [show mayor n=n by unfold mayor;omega]
        exact ⟨0,(fecha_cero (by omega)).mpr l,by change clave n=n;rw [clave,ite_eq_left (show n%3=1 from h)]⟩
  · rintro ⟨⟨p,f⟩,d,u,r⟩
    have px : 0<x := by omega
    cases d with
    | zero =>
      have t := (fecha_cero px).mp u
      have b : x%3=1 := by
        by_contra g
        have := tres (show x%3=0 by omega)
        omega
      change clave x=n at r
      rw [clave,ite_eq_left b] at r
      subst n
      obtain ⟨e,y⟩ := impar_fila h p
      unfold menor at y
      unfold Empate mayor
      omega
    | succ d =>
      by_cases b : iterar (d+1) x%3=1
      · rw [clave,ite_eq_left b] at r
        obtain ⟨w,l⟩ := (exacta px).mp u
        rw [CodexBVisita.paso] at b r
        have j := unico_brazo b (rfl : T (iterar d x)=_)
        rw [directo b,←j] at l
        have q : der n=x := by unfold der;rw [←r,←j,w]
        have := (izquierda h).2
        unfold Empate mayor
        omega
      · rw [clave,ite_eq_right b] at r
        exact ((baja_v h (by omega) p).mp ⟨d,u,r.symm⟩).imp_right And.left

theorem sin_empate {m : ℕ} (h : Fila n) (k : Fila m) (a : ¬Empate n)
    (b : ¬Empate m) (g : mayor n=mayor m) : n=m := by
  obtain ⟨_,i,p,r⟩ := (baja (x:=mayor n) h).mp ⟨a,rfl⟩
  obtain ⟨_,j,q,s⟩ := (baja (x:=mayor n) k).mp ⟨b,g⟩
  have e := CodexBVisita.unica p q
  subst j
  omega

end CodexBFila

#print axioms CodexBFila.cotas
#print axioms CodexBFila.par
#print axioms CodexBFila.impar_fila
#print axioms CodexBFila.baja
#print axioms CodexBFila.sin_empate
