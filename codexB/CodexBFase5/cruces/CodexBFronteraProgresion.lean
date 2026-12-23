import CodexBFronteraClase
import CodexBCopiaOrdenada

/- Codex B · Nueva demostración para dos grupos y una progresión cualquiera.
   Una sola fila de la copia ordenada enlaza el índice t con el índice 2t
   en una progresión completa. Sólo se usa la clase del m que se fija. -/
namespace CodexBFronteraProgresion
open Auditoria CodexBPliegue CodexBFronteraClase CodexBCopiaOrdenada IgualdadIdentitaria
variable {u r a b m y : ℕ} {f : ℕ → ℝ}

theorem corre (p : Cambios f) (l : 0<u) (a b : ℕ) :
    Casi (fun n=>f (u*n+a)) (fun n=>f (u*n+b)) := by
  have base (z : ℕ) : Casi (fun n=>f (u*n)) (fun n=>f (u*n+z)) := by
    induction z with
    | zero => exact Casi.exacta (fun _=>rfl)
    | succ z ih =>
      rw [show (fun n=>f (u*n+z.succ))=(fun n=>f (u*n+z+1)) by
        funext n;rw [Nat.add_succ]]
      exact ih.cadena (Casi.restricta p l z)
  exact (base a).simetria.cadena (base b)

theorem une (h : Cambios f) (l : 0<b)
    (g : ∀ n, f (2*(a+b*n))=f (a+b*n)) : Arbol (fun n=>f (a+b*n)) := by
  apply Casi.reunir (m:=2) (by decide)
  intro j v
  have t := corre h (by omega : 0<2*b) (a+b*j) (2*a)
  have x (n : ℕ) : f (a+b*((2*n+j)/2))=f (2*b*n+2*a) := by
    rw [show (2*n+j)/2=n by omega, show 2*b*n+2*a=2*(a+b*n) by ring,g]
  simp only [x,show ∀ n:ℕ, a+b*(2*n+j)=2*b*n+(a+b*j) by intro n;ring]
  exact t

theorem enlace (l : 0<u) (r : ℕ) :
    ∃ a b, 0<b ∧ ∀ n, Identicos (u*(2*(a+b*n))+r) (u*(a+b*n)+r) := by
  let M := 2*u
  have k : 0<M := by unfold M;omega
  obtain ⟨w,hw,g⟩ := construye k (2*r)
  obtain ⟨D,h⟩ := g w le_rfl 0 0
  obtain ⟨t,e⟩ := h D le_rfl
  refine ⟨t 1,2^D,by positivity,fun n=>?_⟩
  let z := 1+periodo M w*n
  have q : z%3≠0 := by
    have v : 3∣periodo M w*n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : w≠0)) M) n
    unfold z
    omega
  have j (s : ℕ) (a : s≤2*r) : Identicos (M*(t 1+2^D*n)+s) z := by
    have p := identidad e q ((Nat.div_le_self s M).trans a) (Nat.mod_lt s k)
    have f : s%M+M*(t z+s/M)=M*(t 1+2^D*n)+s := by
      have d : t z=t 1+2^D*n := e.1 _ _
      rw [d,mul_add M _ (s/M)]
      have := Nat.mod_add_div s M
      omega
    rwa [f] at p
  have o : Identicos (2*(u*(t 1+2^D*n)+r)) (u*(t 1+2^D*n)+r) := by
    refine ⟨1,0,?_⟩
    change paso (2*_)=_
    rw [paso_par (by omega)]
    simp [camino]
  have v := j r (by omega)
  have k' := j (2*r) le_rfl
  unfold M at v k'
  rw [show 2*u*(t 1+2^D*n)=u*(2*(t 1+2^D*n)) by ring] at v
  rw [show 2*u*(t 1+2^D*n)+2*r=2*(u*(t 1+2^D*n)+r) by ring] at k'
  exact identicos_trans v (identicos_trans (identicos_symm k') o)

theorem vecinos (p : 0<m) (q : 0<y) (e : ¬Identicos m y) (l : 0<u) (r : ℕ) :
    ¬Cambios (fun n=>marca m (u*n+r)) := by
  intro h
  obtain ⟨a,b,s,v⟩ := enlace l r
  have g := une (a:=a) h s (fun n=>misma _ (v n))
  apply continua p q e (Nat.mul_pos l s) (u*a+r)
  simpa only [mul_add,mul_assoc,show ∀n:ℕ, u*a+u*(b*n)+r=u*(b*n)+(u*a+r)
    by intro n;ring] using g

end CodexBFronteraProgresion
#print axioms CodexBFronteraProgresion.une
#print axioms CodexBFronteraProgresion.enlace
#print axioms CodexBFronteraProgresion.vecinos
