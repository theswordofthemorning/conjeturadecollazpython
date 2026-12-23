import CodexBRamasCaja
import PadrePar

/- Codex B · La hipótesis fila por fila es la reserva de F4-125.
   Instancia sin datos externos para 65535. -/
namespace CodexBPadresCaja
open Salidas Reinicios CodexBVisita CodexBFila CodexBPrimerExceso CodexBRamasCaja
open CodexBFinito CodexBEnlaceFG
variable {x y b a C M i j s v K : ℕ}

def indice (x : ℕ) := if x%3=0 then 3*x+1 else x

def Separado (x C M i : ℕ) : Prop :=
  1<x ∧ Admite x ∧ Primera x (fecha x) ∧
  (∃ y, 0<y ∧ y<x ∧ iterar i y=iterar (fecha x) x) ∧
  Activo (C*x) x ∧ CodexBFila.mayor (indice x)=x ∧
  ∃ n, Enlace n (indice x) ∧ C*x<2*n ∧ M*indice x<n

theorem dos_caminos (g : Separado x C M i) (l : 0<y) (m : y<x)
    {d : ℕ} (t : iterar d y=iterar j x) :
    (∃ k≤d, C*x<iterar k y) ∨ (∃ k≤j, C*x<iterar k x) := by
  by_contra! q
  exact incompatible g.2.2.2.2.1 l m t q.1 q.2

theorem todo_socio (g : Separado x C M i) (hc : 2≤C) (l : 0<y) (m : y<x)
    (e : iterar j y=iterar (fecha x) x) : ∃ k≤j, C*x<iterar k y := by
  rcases dos_caminos g l m e with r|⟨k,p,q⟩
  · exact r
  have t := p.trans (inicial g.2.1).1
  have u : 2^k≤2 := Nat.pow_le_pow_right (by decide) t
  exact (q.not_ge ((CodexBReservaCaja.cota x k).trans
    (Nat.mul_le_mul_right _ (u.trans hc)))).elim

theorem separa (p : Admite x) (t : 8*M≤C) (hc : 0<C) (g : Activo (C*x) x)
    (l : 0<y) (m : y<x) (e : iterar i y=iterar (fecha x) x) :
    Separado x C M i := by
  obtain ⟨u,d⟩ := exacto p e l m
  have f := CodexBCorrespondencia.clave_fila p u
  change clave _=indice x at d
  rw [d] at f
  have r := ((baja f).mpr ⟨p,_,u,d⟩).2.symm
  obtain ⟨n,h,_⟩ := CodexBEnlaceFG.desde f
  have k := (lista_iff p (Nat.le_mul_of_pos_left _ hc)).mp g
  have o : C*x<2*n := lt_of_not_ge (fun z=>k ⟨n,h.1,z,h.2.2.trans r⟩)
  refine ⟨by omega,p,u,⟨y,l,m,e⟩,g,r,n,h,o,?_⟩
  have j : indice x≤4*x := by unfold indice;split <;> omega
  have a := Nat.mul_le_mul_left (2*M) j
  have b := Nat.mul_le_mul_right x t
  linarith only [a,b,o]

theorem progresion (p : Admite a) (w : 11≤peso 16 a) (r : RelojPar.reserva a)
    (hc : 65536≤C) (t : 8*M≤C) (n : 2*C≤s) (q : 4*C*(a+32)≤K) :
    ∃ A i, a<A ∧ i≤12*(K+1)+4 ∧ ∀ j,
      let x := A+2^(16+s)*3^(K+espera K)*j
      x%589824=a%589824 ∧ Separado x C M i := by
  obtain ⟨v,d,l,g,f⟩ := doble p K s
  have h : 0<a := by have := p.1;omega
  have k : 2≤K := by
    have u := Nat.le_mul_of_pos_right (4*C) (show 0<a+32 by omega)
    omega
  refine ⟨RelojPar.origen a K v,espera K+d,?_,by unfold espera;omega,?_⟩
  · have hv : 0<3^K*v := Nat.mul_pos (by positivity) l
    unfold RelojPar.origen;omega
  intro j
  let u := v+2^s*3^(espera K)*j
  let x := RelojPar.origen a K u
  have e : RelojPar.origen a K v+2^(16+s)*3^(K+espera K)*j=x := by
    unfold x u RelojPar.origen
    rw [pow_add,pow_add]
    ring
  dsimp only
  rw [e]
  obtain ⟨z,c,y⟩ := misma (x:=x) (a:=a) (v:=u) rfl k
  have px : Admite x := by unfold Admite;rw [c,y];exact p
  have b := CodexBReservaCaja.coeficiente h w (x:=x) (v:=u) rfl
    (by unfold u;omega) (by omega) q
  obtain ⟨hy,y',g',m',a'⟩ := f j
  have ac := CodexBReservaCaja.altura h w r (x:=x) (v:=u) (K:=K) rfl hc b n hy
  have ef : fecha a=fecha x := by unfold fecha;rw [y]
  refine ⟨z,separa px t (by omega) ac g' m' ?_⟩
  rw [←ef]
  exact a'

theorem todos (p : Admite a) (w : 11≤peso 16 a) (r : RelojPar.reserva a) (M : ℕ) :
    ∃ A D i, a<A ∧ 0<D ∧ ∀ j, (A+D*j)%589824=a%589824 ∧
      Separado (A+D*j) (65536+8*M) M i := by
  let c := 65536+8*M
  let k := 4*c*(a+32)
  obtain ⟨A,i,l,_,f⟩ := progresion p w r (by unfold c;omega : 65536≤c)
    (by unfold c;omega : 8*M≤c) (le_refl _) (le_refl _)
  exact ⟨A,2^(16+2*c)*3^(k+espera k),i,l,by positivity,f⟩

theorem padre_65535 (M : ℕ) :
    ∃ A D i, 65535<A ∧ 0<D ∧ ∀ j, (A+D*j)%589824=65535 ∧
      Separado (A+D*j) (65536+8*M) M i :=
  todos (a:=65535) (by unfold Admite;decide) (by decide +kernel) RelojPar.caso M

end CodexBPadresCaja

#print axioms CodexBPadresCaja.dos_caminos
#print axioms CodexBPadresCaja.todo_socio
#print axioms CodexBPadresCaja.separa
#print axioms CodexBPadresCaja.progresion
#print axioms CodexBPadresCaja.todos
#print axioms CodexBPadresCaja.padre_65535
