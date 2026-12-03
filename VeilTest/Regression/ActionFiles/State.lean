module
public import Veil
veil module Counter
individual enabled : Bool
individual broken : Bool
after_init {
  enabled := false
  broken := false
}
end Counter
