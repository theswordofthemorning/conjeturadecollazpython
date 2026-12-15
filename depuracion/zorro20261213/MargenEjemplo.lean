/- Obstrucción al umbral de 8964 diezmilésimas en el primer sitio.
   El núcleo comprueba las dos trayectorias y las preimágenes. -/
import MargenVisita
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def origen : Nat := 1801328094725974469508472785692412817265748063878313219892896263419027221547821241982148636914817676450067945421555760908023437335795087863800759954839062911733232423501849477509907495232768237161251137387384811234216158711065655862160041901705480012233023698074049055274700325584464272300201409095562130775027372112145506467189277415231803283351244509815814148439552629327835052359351192013381010349383582097746232738856548596957438464289563413887913854339492243624450893519708127171186310558436315653968526201915421025901868026624585521845509745300594602318954045265105460752762698418885522376856297096143070451432571723297025226047574776999845991726980951049535204716399333036655536830590709969678920266424564078242371338183762250384885740887035

def sin (lim : Nat) : Nat → Nat → Bool
  | 0,x => lim≤x
  | k+1,x => lim≤x && sin lim k (2*x) && (x%3 != 2 || sin lim k ((2*x-1)/3))

theorem excluye {lim k x j u : Nat} (s : sin lim k x) (b : j≤k)
    (e : iterar j u=x) : lim≤u := by
  induction k generalizing j x with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    subst x
    simpa [sin] using s
  | succ k ih =>
    simp only [sin,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at s
    cases j with
    | zero => rw [iterar] at e; exact e.symm ▸ s.1.1
    | succ j =>
      rw [sumar j 1,iterar,iterar] at e
      have z := marcha (iterar j u)
      rw [e] at z
      unfold Paso at z
      rcases z with ⟨_,v⟩|⟨_,v⟩
      · exact ih s.1.2 (j:=j) (by omega) (by omega)
      exact ih (s.2.resolve_left (by omega)) (j:=j) (by omega) (by omega)

def fila (n i x y : Nat) : Bool :=
  n≤x && 2*x≤17*n && 2*y≤17*n && (i==2486 || x != y) &&
  (2445≤i || sin n (min i 5) x) &&
  (i != 2445 || (x%27==20 && 16*(x/27)+11<n && sin (8964*n/10000+1) 15 x))

def tabla (n : Nat) : Nat → Nat → Nat → Bool
  | 0,x,y => fila n 2486 x y
  | k+1,x,y => fila n (2485-k) x y && tabla n k (T x) (T y)

set_option maxHeartbeats 500000000 in
theorem lista : tabla origen 2486 origen (origen+1) := by decide +kernel

set_option maxHeartbeats 200000000 in
theorem fusion : iterar 2486 origen=iterar 2486 (origen+1) ∧
    peso 2486 origen=peso 2486 (origen+1) := by decide +kernel

#print axioms lista
#print axioms fusion
end Franjas.Margen
