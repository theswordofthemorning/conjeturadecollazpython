import CodexBPasoTernario
import CodexBFranjas

/- Codex B · Una cima seguida de divisiones que alcanzan el primer
   paso del mínimo obliga a volver en L. -/
namespace CodexBRegreso
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBPermanencia
open CodexBEntrada CodexBCima CodexBRecorrido CodexBCadenas CodexBRayo
open CodexBMarcasAltura CodexBPasoTernario
variable {x y z b c d m u v i j k : ℕ}

theorem despues_pares (t : 2^d*u≤b) (r : Sale b (2^d*u) z) : Sale b u z := by
  have w := CodexBPermanencia.tras
    (i:=d) (fun j l=>(acotada j l.le).trans t) r
  rwa [CodexBPasoTernario.baja] at w

theorem siguiente (a : Raices.Minimo m) : m<T m ∧ T m%3≠0 := by
  have := crece (cumple a).1
  omega

theorem cierra_al_bajar (a : Raices.Minimo m) (e : b+1=2^d*T m)
    (f : 2≤d) (p : Admite x) (l : x≤b) (g : Sale b x (b+1)) :
    Identicos m x ∧ Vuelve x := by
  obtain ⟨i,w,_⟩ := hasta g
  have llega : iterar (i+d) x=T m := by rw [sumar,w,e,CodexBPasoTernario.baja]
  have eq := (CodexBIdentidad.shortcut m x).mpr ⟨1,i+d,llega.symm⟩
  refine ⟨eq,?_⟩
  by_contra h
  have fuga_m := fuga.mp ((en_clase a p eq).mp h).1
  have hx : 0<x := by have := p.1;omega
  obtain ⟨z,t,_⟩ := lider hx l g
  have rel : Identicos x z := by
    obtain ⟨k,r,_⟩ := hasta t.2.2.1
    exact (CodexBIdentidad.shortcut _ _).mpr ⟨i,k,w.trans r.symm⟩
  have uz := a.2 _ t.1 (identicos_trans eq rel)
  have low : m<z := by
    by_contra! k
    obtain ⟨j,r,_⟩ := hasta t.2.2.1
    have k' : z=m := by omega
    subst z
    have d' : iterar (j+d) m=iterar 1 m := by rw [sumar,r,e,CodexBPasoTernario.baja];rfl
    have : j+d=1 := fuga_m d'
    omega
  apply h
  apply cierre p
  refine ⟨l,g,z,t,?_⟩
  rintro ⟨s,_,u,az,cz⟩
  have r := CodexBPrimerExceso.despues t.2.2.1 (show b≤b+1 by omega) az
  rw [e] at r
  have f' := despues_pares (le_refl _) r
  rw [←e] at f'
  exact cz _ a.1 low (.dentro (by omega) f')

theorem dos_impares (h : x+5=8*v) :
    x%2=1 ∧ (T x)%2=1 ∧ T (T x)=2*(9*v-5) ∧
    x<T x ∧ T x<2*(9*v-5) ∧ cima x=2*(9*v-5) := by
  have p : x%2=1 := by omega
  have t : (T x)%2=1 := by unfold T;split <;> omega
  have r : T (T x)=2*(9*v-5) := by unfold T;split_ifs <;> omega
  have u : T x<2*(9*v-5) := by rw [←r];exact (crece t).1
  refine ⟨p,t,r,(crece p).1,u,?_⟩
  exact fin_unico (correcta x).1 (.mas p (.mas t (r ▸ Sube.aqui _)))
    (correcta x).2 (by omega)

theorem inmediato (p : Admite x) (h : cima x=2*y) (a : y%36=31) : L x=y := by
  have e : fila x=y := by unfold fila;omega
  rw [aplica p,e]
  exact (CodexBFinito.aplica (by unfold Fila;omega : Fila y)).mpr
    (CodexBFranjas.treinta_y_uno a)

theorem corre (k : ℕ) (h : 3∣v) (t : x+5=8^(k+1)*v)
    (f : b+1+10=2*(9^(k+1)*v)) :
    Admite x ∧ 2*x≤b ∧ Sale b x (b+1) ∧
    ∀ i<k, L^[i] x<L^[i+1] x := by
  have p : Admite x := by
    have z : 3∣8^(k+1)*v := dvd_mul_of_dvd_right h _
    rw [pow_succ',mul_assoc] at t z
    unfold Admite
    omega
  induction k generalizing x v with
  | zero =>
    change x+5=8*v at t
    change b+1+10=2*(9*v) at f
    obtain ⟨_,_,g,m,l,_⟩ := dos_impares t
    refine ⟨p,by omega,Sale.dentro (by omega) (.dentro (by omega) ?_),by intros;omega⟩
    rw [show T (T x)=b+1 by omega]
    exact Sale.fuera (by omega)
  | succ k ih =>
    let r := 8^(k+1)*v
    have t' : x+5=8*r := by rw [t,pow_succ',mul_assoc]
    obtain ⟨_,_,g,m,l,c⟩ := dos_impares t'
    let y := 9*r-5
    have e : y+5=9*r := by unfold y;omega
    have py : y%36=31 := by
      have d : 4∣r := by
        refine dvd_mul_of_dvd_left ?_ _
        rw [pow_succ']
        exact dvd_mul_of_dvd_left (by decide) _
      omega
    have ey : y+5=8^(k+1)*(9*v) := by rw [e];unfold r;ring
    have a : b+1+10=2*(9^(k+1+1)*v) := f
    rw [pow_succ _ (k+1),mul_assoc (9^(k+1))] at a
    obtain ⟨_,j,s,d⟩ := ih (v:=9*v) (dvd_mul_of_dvd_left (by decide) _) ey a
      (by unfold Admite;omega)
    have le := inmediato p (show cima x=2*y from c) py
    change T (T x)=2*y at g
    change T x<2*y at l
    refine ⟨p,by omega,Sale.dentro (by omega) (.dentro (by omega) ?_),?_⟩
    · rw [g]
      exact .dentro j (by simpa [T] using s)
    intro i q
    cases i with
    | zero => change x<L x;omega
    | succ i =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply _ (i+1),le]
      exact d i (by omega)

end CodexBRegreso

#print axioms CodexBRegreso.cierra_al_bajar
#print axioms CodexBRegreso.dos_impares
#print axioms CodexBRegreso.inmediato
#print axioms CodexBRegreso.corre
